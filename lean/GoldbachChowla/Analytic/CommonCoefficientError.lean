import GoldbachChowla.Analytic.CommonCoefficientGcdFormula
import GoldbachChowla.Analytic.CommonCoefficientMainTerm

/-! Finite error transfer for the actual common coefficients. The input
bounds concern the actual GY sums at their actual gcd-cofactor cutoffs. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

private theorem common_abs_muR_le_one (n : ℕ) : |muR n| ≤ 1 := by
  unfold muR
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

private theorem common_outer_weight_le_one (b : ℕ) (hb : 0 < b) :
    |muR b / ((b : ℝ) * Nat.totient b)| ≤ 1 := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hp1 : (1 : ℝ) ≤ Nat.totient b := by exact_mod_cast Nat.totient_pos.mpr hb
  have hd : (0 : ℝ) < (b : ℝ) * Nat.totient b := by positivity
  have hd1 : (1 : ℝ) ≤ (b : ℝ) * Nat.totient b := by
    simpa only [one_mul] using
      mul_le_mul hb1 hp1 (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (0 : ℝ) ≤ b)
  rw [abs_div, abs_of_pos hd]
  apply (div_le_one hd).mpr
  exact (common_abs_muR_le_one b).trans hd1

theorem common_gcd_weighted_error_bound (N B : ℕ) (E : ℝ) (hE : 0 ≤ E)
    (F : ℕ → ℕ → ℝ)
    (hF : ∀ b ∈ (Finset.Icc 1 B).filter (fun b => b.Coprime N),
      ∀ r ∈ b.divisors, |F b r| ≤ E) :
    |∑ b ∈ (Finset.Icc 1 B).filter (fun b => b.Coprime N),
      (muR b / ((b : ℝ) * Nat.totient b)) *
        ∑ r ∈ b.divisors, muR r * F b r| ≤ (B : ℝ) ^ 2 * E := by
  have hinner (b : ℕ) (hb : b ∈ (Finset.Icc 1 B).filter (fun b => b.Coprime N)) :
      |∑ r ∈ b.divisors, muR r * F b r| ≤ (b.divisors.card : ℝ) * E := by
    calc
      _ ≤ ∑ r ∈ b.divisors, |muR r * F b r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ b.divisors, E := by
        apply Finset.sum_le_sum
        intro r hr
        rw [abs_mul]
        simpa only [one_mul] using
          mul_le_mul (common_abs_muR_le_one r) (hF b hb r hr) (abs_nonneg _) zero_le_one
      _ = _ := by simp
  have hcard : (((Finset.Icc 1 B).filter (fun b => b.Coprime N)).card : ℝ) ≤ B := by
    exact_mod_cast (show ((Finset.Icc 1 B).filter (fun b => b.Coprime N)).card ≤ B from
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp))
  calc
    _ ≤ ∑ b ∈ (Finset.Icc 1 B).filter (fun b => b.Coprime N),
        |(muR b / ((b : ℝ) * Nat.totient b)) *
          ∑ r ∈ b.divisors, muR r * F b r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ (Finset.Icc 1 B).filter (fun b => b.Coprime N),
        (b.divisors.card : ℝ) * E := by
      apply Finset.sum_le_sum
      intro b hb
      have hbpos : 0 < b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
      rw [abs_mul]
      simpa only [one_mul] using
        mul_le_mul (common_outer_weight_le_one b hbpos) (hinner b hb) (abs_nonneg _) zero_le_one
    _ ≤ ∑ _b ∈ (Finset.Icc 1 B).filter (fun b => b.Coprime N), (B : ℝ) * E := by
      apply Finset.sum_le_sum
      intro b hb
      have hbB : b ≤ B := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
      have hc : (b.divisors.card : ℝ) ≤ B := by
        exact_mod_cast (Nat.card_divisors_le_self b).trans hbB
      exact mul_le_mul_of_nonneg_right hc hE
    _ = (((Finset.Icc 1 B).filter (fun b => b.Coprime N)).card : ℝ) * ((B : ℝ) * E) := by simp
    _ ≤ (B : ℝ) * ((B : ℝ) * E) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

theorem commonPartialMass_error_of_gcd_gy (N B y : ℕ) (_hB : 1 ≤ B) (_hBy : B ≤ y)
    (E0 : ℝ) (hE0 : 0 ≤ E0)
    (h0 : ∀ b ∈ (Finset.Icc 1 B).filter (fun b => b.Coprime N),
      ∀ r ∈ b.divisors, |gyMassPartial (y / r) (b * N)| ≤ E0) :
    |commonPartialMass N B y| ≤ (B : ℝ) ^ 2 * E0 := by
  rw [commonPartialMass_gcd_gy]
  exact common_gcd_weighted_error_bound N B E0 hE0
    (fun b r => gyMassPartial (y / r) (b * N)) h0

theorem commonPartialLog_error_of_gcd_gy (N B y : ℕ) (hB : 1 ≤ B) (hBy : B ≤ y)
    (E0 E1 : ℝ) (hE0 : 0 ≤ E0) (hE1 : 0 ≤ E1) (S : ℕ → ℝ)
    (h0 : ∀ b ∈ (Finset.Icc 1 B).filter (fun b => b.Coprime N),
      ∀ r ∈ b.divisors, |gyMassPartial (y / r) (b * N)| ≤ E0)
    (h1 : ∀ b ∈ (Finset.Icc 1 B).filter (fun b => b.Coprime N),
      ∀ r ∈ b.divisors, |gyLogPartial (y / r) (b * N) - S (b * N)| ≤ E1) :
    |commonPartialLog N B y - S N| ≤
      (B : ℝ) ^ 2 * (E1 + 2 * Real.log y * E0) := by
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hB.trans hBy
  have hlogy : 0 ≤ Real.log (y : ℝ) := Real.log_nonneg hy1
  rw [commonPartialLog_gcd_gy, ← commonCoefficient_gcd_main_term N B hB S]
  have heq :
      (∑ b ∈ (Finset.Icc 1 B).filter (fun b => b.Coprime N),
        (muR b / ((b : ℝ) * Nat.totient b)) *
          ∑ r ∈ b.divisors, muR r *
            (gyLogPartial (y / r) (b * N) -
              (Real.log r + Real.log ((y / r : ℕ) : ℝ)) * gyMassPartial (y / r) (b * N))) -
        (∑ b ∈ (Finset.Icc 1 B).filter (fun b => b.Coprime N),
          (muR b / ((b : ℝ) * Nat.totient b)) *
            ∑ r ∈ b.divisors, muR r * S (b * N)) =
      ∑ b ∈ (Finset.Icc 1 B).filter (fun b => b.Coprime N),
        (muR b / ((b : ℝ) * Nat.totient b)) *
          ∑ r ∈ b.divisors, muR r *
            ((gyLogPartial (y / r) (b * N) - S (b * N)) -
              (Real.log r + Real.log ((y / r : ℕ) : ℝ)) * gyMassPartial (y / r) (b * N)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [heq]
  apply common_gcd_weighted_error_bound N B (E1 + 2 * Real.log y * E0) (by positivity)
  intro b hb r hrmem
  have hbrange := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
  have hbpos : 0 < b := hbrange.1
  have hrpos : 0 < r := Nat.pos_of_mem_divisors hrmem
  have hrb : r ≤ b := Nat.le_of_dvd hbpos (Nat.mem_divisors.mp hrmem).1
  have hry : r ≤ y := hrb.trans (hbrange.2.trans hBy)
  have hxpos : 0 < y / r := Nat.div_pos hry hrpos
  have hxle : y / r ≤ y := Nat.div_le_self _ _
  have hrR : (0 : ℝ) < r := by exact_mod_cast hrpos
  have hxR : (0 : ℝ) < (y / r : ℕ) := by exact_mod_cast hxpos
  have hlogr : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hrpos)
  have hlogx : 0 ≤ Real.log ((y / r : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hxpos)
  have hlogrle : Real.log (r : ℝ) ≤ Real.log y :=
    Real.log_le_log hrR (by exact_mod_cast hry)
  have hlogxle : Real.log ((y / r : ℕ) : ℝ) ≤ Real.log y :=
    Real.log_le_log hxR (by exact_mod_cast hxle)
  have hlogsum : 0 ≤ Real.log r + Real.log ((y / r : ℕ) : ℝ) := add_nonneg hlogr hlogx
  have hlogsumle : Real.log r + Real.log ((y / r : ℕ) : ℝ) ≤ 2 * Real.log y := by linarith
  calc
    _ ≤ |gyLogPartial (y / r) (b * N) - S (b * N)| +
        |(Real.log r + Real.log ((y / r : ℕ) : ℝ)) * gyMassPartial (y / r) (b * N)| := abs_sub _ _
    _ ≤ E1 + (2 * Real.log y) * E0 := by
      apply add_le_add (h1 b hb r hrmem)
      rw [abs_mul, abs_of_nonneg hlogsum]
      exact mul_le_mul hlogsumle (h0 b hb r hrmem) (abs_nonneg _) (by positivity)
    _ = _ := by ring

end GoldbachChowla
