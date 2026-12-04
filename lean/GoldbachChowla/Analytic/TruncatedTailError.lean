import GoldbachChowla.Analytic.TruncatedTailAbel
import GoldbachChowla.Analytic.TriangularModulusSum
import GoldbachChowla.Analytic.DiscreteTailMain

/-! A finite transfer from explicit ordinary full-prefix bounds to the
retained triangular tail. The divisor multiplicity bound is applied only
after the zero Moebius terms with nonsquarefree `d` have been removed.
This adapter neither asserts nor constructs a source BV estimate. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

def triangularProgressionMain (F : Source) (K N q d : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 (N - K * d),
    F N n * Real.log (((N - n : ℕ) : ℝ) / (d : ℝ))) / (q.totient : ℝ)

theorem discreteTailMain_eq_unit_progression_mains (F : Source) (K N B : ℕ) (hK : 0 < K) :
    discreteTailMain F K N B =
      ∑ d ∈ Finset.Icc 1 ((N - 1) / K), muR d *
        ∑ b ∈ (Finset.Icc 1 B).filter (fun b => (b * d).Coprime N),
          muR b * triangularProgressionMain F K N ((b ^ 2).lcm d) d := by
  unfold discreteTailMain
  apply Finset.sum_congr rfl
  intro d hd
  have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
  rw [triangularProgression_window_eq_Icc K N d hK hdpos]
  unfold commonCoefficient
  rw [mul_assoc]
  apply congrArg (fun t : ℝ => muR d * t)
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  unfold triangularProgressionMain
  ring

private theorem truncatedTailError_abs_muR_le_one (n : ℕ) : |muR n| ≤ 1 := by
  unfold muR
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

private theorem sum_muR_mul_eq_squarefree_filter (S : Finset ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ S, muR d * f d) = ∑ d ∈ S.filter Squarefree, muR d * f d := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hsf : Squarefree d
  · simp only [if_pos hsf]
  · have hmu : muR d = 0 := by
      unfold muR
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
      norm_num
    simp only [if_neg hsf, hmu, zero_mul]

theorem squareTruncatedTail_sub_discreteTailMain_eq_squarefree
    (F : Source) (hF : UnitSupport F) (K N B : ℕ) (hK : 0 < K) :
    squareTruncatedTail F K N B - discreteTailMain F K N B =
      ∑ d ∈ (Finset.Icc 1 ((N - 1) / K)).filter Squarefree, muR d *
        ∑ b ∈ (Finset.Icc 1 B).filter (fun b => (b * d).Coprime N), muR b *
          (triangularProgressionSum F K N ((b ^ 2).lcm d) d -
            triangularProgressionMain F K N ((b ^ 2).lcm d) d) := by
  let R : ℕ → ℝ := fun d =>
    ∑ b ∈ (Finset.Icc 1 B).filter (fun b => (b * d).Coprime N), muR b *
      (triangularProgressionSum F K N ((b ^ 2).lcm d) d -
        triangularProgressionMain F K N ((b ^ 2).lcm d) d)
  have hall : squareTruncatedTail F K N B - discreteTailMain F K N B =
      ∑ d ∈ Finset.Icc 1 ((N - 1) / K), muR d * R d := by
    rw [squareTruncatedTail_eq_unit_progression_sums F hF K N B hK,
      discreteTailMain_eq_unit_progression_mains F K N B hK, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    dsimp only [R]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    apply congrArg (fun t : ℝ => muR d * t)
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [hall]
  exact sum_muR_mul_eq_squarefree_filter (Finset.Icc 1 ((N - 1) / K)) R

theorem squareTruncatedTail_error_of_full_prefix_bounds
    (F : Source) (hF : UnitSupport F) (K N B : ℕ) (hK : 0 < K)
    (E : ℕ → ℝ) (hE : ∀ q, 0 ≤ E q)
    (hpref : ∀ d ∈ Finset.Icc 1 ((N - 1) / K),
      ∀ b ∈ (Finset.Icc 1 B).filter (fun b => (b * d).Coprime N), ∀ y ≤ N,
        |(∑ n ∈ (Finset.Icc 1 y).filter (fun n => (b ^ 2).lcm d ∣ N - n), F N n) -
          (∑ n ∈ Finset.Icc 1 y, F N n) / (((b ^ 2).lcm d).totient : ℝ)| ≤
            E ((b ^ 2).lcm d)) :
    |squareTruncatedTail F K N B - discreteTailMain F K N B| ≤
      Real.log N * ∑ q ∈ Finset.Icc 1 (B ^ 2 * ((N - 1) / K)),
        (q.divisors.card : ℝ) * E q := by
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hcut (d : ℕ) (hd : d ∈ Finset.Icc 1 ((N - 1) / K)) : K * d < N := by
    obtain ⟨hdpos, hdmax⟩ := Finset.mem_Icc.mp hd
    have hmul : d * K ≤ N - 1 := (Nat.le_div_iff_mul_le hK).mp hdmax
    have hmul' : K * d ≤ N - 1 := by simpa only [Nat.mul_comm] using hmul
    have hpos : 0 < K * d := Nat.mul_pos hK hdpos
    omega
  have hrow (d : ℕ) (hd : d ∈ Finset.Icc 1 ((N - 1) / K)) :
      |muR d *
        ∑ b ∈ (Finset.Icc 1 B).filter (fun b => (b * d).Coprime N), muR b *
          (triangularProgressionSum F K N ((b ^ 2).lcm d) d -
            triangularProgressionMain F K N ((b ^ 2).lcm d) d)| ≤
        Real.log N * ∑ b ∈ Finset.Icc 1 B, E ((b ^ 2).lcm d) := by
    have hab (b : ℕ) (hb : b ∈ (Finset.Icc 1 B).filter (fun b => (b * d).Coprime N)) :
        |triangularProgressionSum F K N ((b ^ 2).lcm d) d -
          triangularProgressionMain F K N ((b ^ 2).lcm d) d| ≤
            E ((b ^ 2).lcm d) * Real.log N :=
      triangularProgressionSum_error_of_full_prefix_bound F K N ((b ^ 2).lcm d) d
        (E ((b ^ 2).lcm d)) hK (Finset.mem_Icc.mp hd).1 (hcut d hd) (hpref d hd b hb)
    calc
      _ = |muR d| *
          |∑ b ∈ (Finset.Icc 1 B).filter (fun b => (b * d).Coprime N), muR b *
            (triangularProgressionSum F K N ((b ^ 2).lcm d) d -
              triangularProgressionMain F K N ((b ^ 2).lcm d) d)| := abs_mul _ _
      _ ≤ |∑ b ∈ (Finset.Icc 1 B).filter (fun b => (b * d).Coprime N), muR b *
            (triangularProgressionSum F K N ((b ^ 2).lcm d) d -
              triangularProgressionMain F K N ((b ^ 2).lcm d) d)| :=
        mul_le_of_le_one_left (abs_nonneg _) (truncatedTailError_abs_muR_le_one d)
      _ ≤ ∑ b ∈ (Finset.Icc 1 B).filter (fun b => (b * d).Coprime N),
          |muR b * (triangularProgressionSum F K N ((b ^ 2).lcm d) d -
            triangularProgressionMain F K N ((b ^ 2).lcm d) d)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ (Finset.Icc 1 B).filter (fun b => (b * d).Coprime N),
          E ((b ^ 2).lcm d) * Real.log N := by
        apply Finset.sum_le_sum
        intro b hb
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _)
          (truncatedTailError_abs_muR_le_one b)).trans (hab b hb)
      _ ≤ ∑ b ∈ Finset.Icc 1 B, E ((b ^ 2).lcm d) * Real.log N := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro b _ _
        exact mul_nonneg (hE _) hL
      _ = Real.log N * ∑ b ∈ Finset.Icc 1 B, E ((b ^ 2).lcm d) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
  rw [squareTruncatedTail_sub_discreteTailMain_eq_squarefree F hF K N B hK]
  calc
    _ ≤ ∑ d ∈ (Finset.Icc 1 ((N - 1) / K)).filter Squarefree,
        |muR d *
          ∑ b ∈ (Finset.Icc 1 B).filter (fun b => (b * d).Coprime N), muR b *
            (triangularProgressionSum F K N ((b ^ 2).lcm d) d -
              triangularProgressionMain F K N ((b ^ 2).lcm d) d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ (Finset.Icc 1 ((N - 1) / K)).filter Squarefree,
        Real.log N * ∑ b ∈ Finset.Icc 1 B, E ((b ^ 2).lcm d) :=
      Finset.sum_le_sum (fun d hd => hrow d (Finset.mem_filter.mp hd).1)
    _ = Real.log N *
        ∑ d ∈ (Finset.Icc 1 ((N - 1) / K)).filter Squarefree,
          ∑ b ∈ Finset.Icc 1 B, E ((b ^ 2).lcm d) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (triangularModulus_sum_le_divisor_weight_comm B ((N - 1) / K) E hE) hL

end GoldbachChowla
