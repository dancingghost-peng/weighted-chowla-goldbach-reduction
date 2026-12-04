import GoldbachChowla.Analytic.TruncatedTailProgressions
import GoldbachChowla.Analytic.TriangularLogAbel

/-! The triangular logarithmic progression error follows from a literal
ordinary full-prefix discrepancy bound. All center sums are the same
finite source, and division uses the actual totient of the modulus.
No distribution estimate is asserted or supplied in this adapter. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

theorem triangularProgressionSum_error_of_full_prefix_bound
    (F : Source) (K N q d : ℕ) (E : ℝ)
    (hK : 0 < K) (hd : 0 < d) (hcut : K * d < N)
    (hpref : ∀ y ≤ N,
      |(∑ n ∈ (Finset.Icc 1 y).filter (fun n => q ∣ N - n), F N n) -
        (∑ n ∈ Finset.Icc 1 y, F N n) / (q.totient : ℝ)| ≤ E) :
    |triangularProgressionSum F K N q d -
      (∑ n ∈ Finset.Icc 1 (N - K * d),
        F N n * Real.log (((N - n : ℕ) : ℝ) / (d : ℝ))) / (q.totient : ℝ)| ≤
        E * Real.log N := by
  let a : ℕ → ℝ := fun n =>
    (if q ∣ N - n then F N n else 0) - F N n / (q.totient : ℝ)
  have hapref : ∀ y ≤ N, |∑ n ∈ Finset.Icc 1 y, a n| ≤ E := by
    intro y hy
    have heq : (∑ n ∈ Finset.Icc 1 y, a n) =
        (∑ n ∈ (Finset.Icc 1 y).filter (fun n => q ∣ N - n), F N n) -
          (∑ n ∈ Finset.Icc 1 y, F N n) / (q.totient : ℝ) := by
      dsimp only [a]
      rw [Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_div]
    rw [heq]
    exact hpref y hy
  have hrow : triangularProgressionSum F K N q d -
      (∑ n ∈ Finset.Icc 1 (N - K * d),
        F N n * Real.log (((N - n : ℕ) : ℝ) / (d : ℝ))) / (q.totient : ℝ) =
        ∑ n ∈ Finset.Icc 1 (N - K * d),
          a n * Real.log (((N - n : ℕ) : ℝ) / (d : ℝ)) := by
    rw [triangularProgressionSum_eq_prefix F K N q d hK hd,
      Finset.sum_filter, Finset.sum_div, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp only [a]
    by_cases hdiv : q ∣ N - n
    · simp only [if_pos hdiv]
      ring
    · simp only [if_neg hdiv]
      ring
  rw [hrow]
  exact abs_triangular_log_weighted_sum_le a K N d E hK hd hcut hapref

end GoldbachChowla
