import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic

open scoped BigOperators

namespace GoldbachChowla.UnifiedEndpointBudget

open ArithmeticFunction

/-- The signed reflected sum on exactly the integers from 1 through N-1. -/
noncomputable def endpoint (N k : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ico 1 N).filter (fun n => k ∣ N - n),
    vonMangoldt n * ((moebius (N - n) : ℤ) : ℝ)

/-- The center retains the bare endpoint mass, independently of the modulus. -/
noncomputable def discrepancy (N k : ℕ) : ℝ :=
  endpoint N k - endpoint N 1 / (k.totient : ℝ)

def shortModuli (N K : ℕ) : Finset ℕ :=
  (Finset.Ico 1 K).filter (fun k => k.Coprime N)

noncomputable def shortWeight (k : ℕ) : ℝ :=
  ((moebius k : ℤ) : ℝ) * Real.log k

noncomputable def signedError (N K : ℕ) : ℝ :=
  ∑ k ∈ shortModuli N K, shortWeight k * discrepancy N k

noncomputable def centerCoefficient (N K : ℕ) : ℝ :=
  ∑ k ∈ shortModuli N K, shortWeight k / (k.totient : ℝ)

noncomputable def weightedBudget (N K : ℕ) : ℝ :=
  ∑ k ∈ shortModuli N K, (((moebius k : ℤ) : ℝ) ^ 2) * Real.log k * |discrepancy N k|

noncomputable def unweightedBudget (N K : ℕ) : ℝ :=
  ∑ k ∈ shortModuli N K, (((moebius k : ℤ) : ℝ) ^ 2) * |discrepancy N k|

/-- On the physical interval the divisibility test uses the common endpoint class. -/
theorem endpoint_modEq (N k : ℕ) :
    endpoint N k =
      ∑ n ∈ (Finset.Ico 1 N).filter (fun n => n ≡ N [MOD k]),
        vonMangoldt n * ((moebius (N - n) : ℤ) : ℝ) := by
  unfold endpoint
  congr 1
  ext n
  simp only [Finset.mem_filter]
  exact and_congr_right fun hn =>
    (Nat.modEq_iff_dvd' (Finset.mem_Ico.mp hn).2.le).symm

theorem endpoint_prime_square_zero {N p : ℕ} (hp : p.Prime) :
    endpoint N (p ^ 2) = 0 := by
  apply Finset.sum_eq_zero
  intro n hn
  obtain ⟨hnI, hdvd⟩ := Finset.mem_filter.mp hn
  have hnlt := (Finset.mem_Ico.mp hnI).2
  have hnot : ¬ Squarefree (N - n) := by
    intro hs
    have helem := (squarefree_iff_irreducible_sq_not_dvd_of_ne_zero (by omega : N - n ≠ 0)).mp hs
    exact helem p hp (by simpa only [pow_two] using hdvd)
  simp [moebius_eq_zero_of_not_squarefree hnot]

theorem prime_square_discrepancy {N p : ℕ} (hp : p.Prime) :
    discrepancy N (p ^ 2) = -(endpoint N 1 / ((p ^ 2).totient : ℝ)) := by
  rw [discrepancy, endpoint_prime_square_zero hp, zero_sub]

/-- Exact extraction of the center from the short sum. -/
theorem short_sum_split (N K : ℕ) :
    (∑ k ∈ shortModuli N K, shortWeight k * endpoint N k) =
      signedError N K + endpoint N 1 * centerCoefficient N K := by
  unfold signedError centerCoefficient
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  unfold discrepancy
  ring

theorem abs_signedError_le (N K : ℕ) : |signedError N K| ≤ weightedBudget N K := by
  unfold signedError weightedBudget
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro k hk
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).1
  have hlog : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk1)
  unfold shortWeight
  simp only [abs_mul, abs_of_nonneg hlog]
  by_cases hs : Squarefree k
  · have ha : |((moebius k : ℤ) : ℝ)| = 1 := by
      exact_mod_cast abs_moebius_eq_one_of_squarefree hs
    have hsq : (((moebius k : ℤ) : ℝ) ^ 2) = 1 := by
      exact_mod_cast moebius_sq_eq_one_of_squarefree hs
    rw [ha, hsq]
  · simp [moebius_eq_zero_of_not_squarefree hs]

theorem weightedBudget_le (N K : ℕ) (C : ℝ)
    (hlog : ∀ k ∈ shortModuli N K, Real.log k ≤ C) :
    weightedBudget N K ≤ C * unweightedBudget N K := by
  unfold weightedBudget unweightedBudget
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  let t := (((moebius k : ℤ) : ℝ) ^ 2)
  change t * Real.log k * |discrepancy N k| ≤ C * (t * |discrepancy N k|)
  calc
    _ = Real.log k * (t * |discrepancy N k|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hlog k hk)
      (mul_nonneg (sq_nonneg _) (abs_nonneg _))

/-- Finite closing step. The error bound for the actual prime-pair sum is an
analytic input, as are the positive main scale and the reflected budget. -/
theorem prime_pair_lower_of_budget (N K : ℕ) (primePairs main error δ : ℝ)
    (herror : |primePairs - main - signedError N K| ≤ error)
    (hbudget : weightedBudget N K ≤ (1 - δ) * main)
    (hmargin : error ≤ δ * main / 2) :
    δ * main / 2 ≤ primePairs := by
  have hleft := (abs_le.mp herror).1
  have hsign := (abs_le.mp (abs_signedError_le N K)).1
  linarith

end GoldbachChowla.UnifiedEndpointBudget

