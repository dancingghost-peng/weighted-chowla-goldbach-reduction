import GoldbachChowla.Analytic.CommonGcdPartition
import GoldbachChowla.Analytic.CenterCoefficient

/-! Exact finite gcd/cofactor formulas for the actual retained common
coefficients. All logarithmic cutoffs remain natural-number quotients. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

theorem common_fixed_b_gcd_weighted (N b y : ℕ) (hb : 0 < b)
    (hbN : b.Coprime N) (f : ℕ → ℝ) :
    (∑ d ∈ (Finset.Icc 1 y).filter (fun d => d.Coprime N),
      muR d * f d / (Nat.totient ((b ^ 2).lcm d) : ℝ)) =
      (1 / ((b : ℝ) * Nat.totient b)) *
        ∑ r ∈ b.divisors, muR r *
          ∑ u ∈ gyUnitDivisors (y / r) (b * N),
            muR u * f (r * u) / (Nat.totient u : ℝ) := by
  calc
    _ = ∑ d ∈ Finset.Icc 1 y, muR d *
        (if d.Coprime N then f d / (Nat.totient ((b ^ 2).lcm d) : ℝ) else 0) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : d.Coprime N <;> simp [hd] <;> ring
    _ = ∑ r ∈ b.divisors,
        ∑ u ∈ (Finset.Icc 1 (y / r)).filter (fun u => u.Coprime b),
          muR r * muR u *
            (if (r * u).Coprime N then
              f (r * u) / (Nat.totient ((b ^ 2).lcm (r * u)) : ℝ) else 0) :=
      muR_sum_gcd_partition b y hb _
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hrmem
      have hr : r ∣ b := (Nat.mem_divisors.mp hrmem).1
      have hrN : r.Coprime N := Nat.Coprime.of_dvd_left hr hbN
      simp only [gyUnitDivisors, Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : u.Coprime b
      · by_cases huN : u.Coprime N
        · have hruN : (r * u).Coprime N :=
            Nat.coprime_mul_iff_left.mpr ⟨hrN, huN⟩
          have hubN : u.Coprime (b * N) :=
            Nat.coprime_mul_iff_right.mpr ⟨hu, huN⟩
          simp only [if_pos hu, if_pos hruN, if_pos hubN]
          rw [common_totient_lcm_cofactor b r u hr hu]
          push_cast
          simp only [div_eq_mul_inv, mul_inv]
          ring
        · have hruN : ¬ (r * u).Coprime N :=
            fun h => huN (Nat.coprime_mul_iff_left.mp h).2
          have hubN : ¬ u.Coprime (b * N) :=
            fun h => huN (Nat.coprime_mul_iff_right.mp h).2
          simp only [if_pos hu, if_neg hruN, if_neg hubN, mul_zero]
      · have hubN : ¬ u.Coprime (b * N) :=
          fun h => hu (Nat.coprime_mul_iff_right.mp h).1
        simp only [if_neg hu, if_neg hubN, mul_zero]

/-- Finite exchange of the two coefficient sums, followed by the actual
gcd/cofactor partition. The function `f` is evaluated at `r*u`. -/
theorem commonWeightedPartial_gcd_formula (N B y : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ Finset.Icc 1 y, commonCoefficient N B d * f d) =
      ∑ b ∈ (Finset.Icc 1 B).filter (fun b => b.Coprime N),
        (muR b / ((b : ℝ) * Nat.totient b)) *
          ∑ r ∈ b.divisors, muR r *
            ∑ u ∈ gyUnitDivisors (y / r) (b * N),
              muR u * f (r * u) / (Nat.totient u : ℝ) := by
  have hrestrict : (∑ d ∈ Finset.Icc 1 y, commonCoefficient N B d * f d) =
      ∑ d ∈ (Finset.Icc 1 y).filter (fun d => d.Coprime N),
        commonCoefficient N B d * f d := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hdnot
    have hn : ¬ d.Coprime N := by
      intro hc
      exact hdnot (Finset.mem_filter.mpr ⟨hd, hc⟩)
    rw [commonCoefficient_zero_of_not_coprime N B d hn, zero_mul]
  calc
    _ = ∑ d ∈ (Finset.Icc 1 y).filter (fun d => d.Coprime N),
        ∑ b ∈ (Finset.Icc 1 B).filter (fun b => b.Coprime N),
          muR b * (muR d * f d / (Nat.totient ((b ^ 2).lcm d) : ℝ)) := by
      rw [hrestrict]
      apply Finset.sum_congr rfl
      intro d hd
      rw [commonCoefficient_coprime N B d (Finset.mem_filter.mp hd).2,
        Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = ∑ b ∈ (Finset.Icc 1 B).filter (fun b => b.Coprime N),
        muR b * ∑ d ∈ (Finset.Icc 1 y).filter (fun d => d.Coprime N),
          muR d * f d / (Nat.totient ((b ^ 2).lcm d) : ℝ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      exact (Finset.mul_sum _ _ _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b hbmem
      obtain ⟨hbrange, hbN⟩ := Finset.mem_filter.mp hbmem
      have hb : 0 < b := (Finset.mem_Icc.mp hbrange).1
      rw [common_fixed_b_gcd_weighted N b y hb hbN f]
      ring

theorem commonPartialMass_gcd_gy (N B y : ℕ) :
    commonPartialMass N B y =
      ∑ b ∈ (Finset.Icc 1 B).filter (fun b => b.Coprime N),
        (muR b / ((b : ℝ) * Nat.totient b)) *
          ∑ r ∈ b.divisors, muR r * gyMassPartial (y / r) (b * N) := by
  simpa only [commonPartialMass, mul_one, gyMassPartial] using
    commonWeightedPartial_gcd_formula N B y (fun _ => 1)

private theorem common_log_cofactor_gy (r x M : ℕ) (hr : 0 < r) :
    (∑ u ∈ gyUnitDivisors x M,
      muR u * (-Real.log ((r * u : ℕ) : ℝ)) / (Nat.totient u : ℝ)) =
      gyLogPartial x M - (Real.log r + Real.log x) * gyMassPartial x M := by
  by_cases hx : x = 0
  · simp [hx, gyUnitDivisors, gyMassPartial, gyLogPartial]
  · have hxR : (x : ℝ) ≠ 0 := by exact_mod_cast hx
    have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    unfold gyLogPartial gyMassPartial
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    have hu0 : 0 < u := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
    have huR : (u : ℝ) ≠ 0 := by exact_mod_cast hu0.ne'
    rw [Nat.cast_mul, Real.log_mul hrR huR, Real.log_div hxR huR]
    ring

theorem commonPartialLog_gcd_gy (N B y : ℕ) :
    commonPartialLog N B y =
      ∑ b ∈ (Finset.Icc 1 B).filter (fun b => b.Coprime N),
        (muR b / ((b : ℝ) * Nat.totient b)) *
          ∑ r ∈ b.divisors, muR r *
            (gyLogPartial (y / r) (b * N) -
              (Real.log r + Real.log ((y / r : ℕ) : ℝ)) *
                gyMassPartial (y / r) (b * N)) := by
  rw [commonPartialLog, commonWeightedPartial_gcd_formula N B y (fun d => -Real.log d)]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  apply Finset.sum_congr rfl
  intro r hrmem
  rw [common_log_cofactor_gy r (y / r) (b * N) (Nat.pos_of_mem_divisors hrmem)]

end GoldbachChowla
