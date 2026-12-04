import GoldbachChowla.Analytic.WheelBonferroniTail
import GoldbachChowla.Analytic.WheelGrowth
import Mathlib.NumberTheory.Harmonic.Bounds

/-! The weighted finite bounds for the actual local wheel factor. A harmonic
bound for the reciprocal mass uses all integers, requiring no Mertens theorem. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

def wheelDensityPrimes (a N : ℕ) : Finset ℕ :=
  (wheelPrimes a N).filter (fun p => ¬ p ∣ N)

def wheelDensityParameter (p : ℕ) : ℝ := 1 / ((p : ℝ)-1)

def wheelReciprocalMass (a N : ℕ) : ℝ :=
  ∑ p ∈ wheelDensityPrimes a N, wheelDensityParameter p

def wheelDensityTruncation (a N r : ℕ) : ℝ :=
  wheelMultiplier a N * weightedBonferroni (wheelDensityPrimes a N) wheelDensityParameter r

theorem wheelDensityParameter_mem_unitInterval (a N p : ℕ)
    (hp : p ∈ wheelDensityPrimes a N) :
    0 ≤ wheelDensityParameter p ∧ wheelDensityParameter p ≤ 1 := by
  have hpw := (Finset.mem_filter.mp hp).1
  have hp2 : (2 : ℝ) ≤ p := by
    exact_mod_cast (prime_of_mem_wheelPrimes a N p hpw).two_le
  unfold wheelDensityParameter
  constructor
  · exact div_nonneg zero_le_one (by linarith)
  · apply (div_le_iff₀ (show 0 < (p : ℝ)-1 by linarith)).mpr
    linarith

theorem wheelReciprocalMass_nonneg (a N : ℕ) : 0 ≤ wheelReciprocalMass a N :=
  Finset.sum_nonneg (fun p hp => (wheelDensityParameter_mem_unitInterval a N p hp).1)

theorem wheelLocalFactor_eq_densityProduct (a N : ℕ) :
    wheelLocalFactor a N = wheelMultiplier a N *
      ∏ p ∈ wheelDensityPrimes a N, (1-wheelDensityParameter p) := rfl

theorem wheelDensityTruncation_adjacent (a N r : ℕ) (hr : Even r) :
    wheelDensityTruncation a N (r+1) ≤ wheelLocalFactor a N ∧
      wheelLocalFactor a N ≤ wheelDensityTruncation a N r := by
  have h := weightedBonferroni_adjacent (wheelDensityPrimes a N) wheelDensityParameter r hr
    (fun p hp => wheelDensityParameter_mem_unitInterval a N p hp)
  exact ⟨mul_le_mul_of_nonneg_left h.1 (wheelMultiplier_nonneg a N),
    mul_le_mul_of_nonneg_left h.2 (wheelMultiplier_nonneg a N)⟩

theorem wheelDensityTruncation_error_le_factorial (a N r : ℕ) :
    |wheelDensityTruncation a N r - wheelLocalFactor a N| ≤
      wheelMultiplier a N *
        (wheelReciprocalMass a N)^(r+1) / ((r+1).factorial : ℝ) := by
  rw [wheelDensityTruncation, wheelLocalFactor_eq_densityProduct, ← mul_sub,
    abs_mul, abs_of_nonneg (wheelMultiplier_nonneg a N)]
  have h := weightedBonferroni_error_le_factorial (wheelDensityPrimes a N)
    wheelDensityParameter r (fun p hp => wheelDensityParameter_mem_unitInterval a N p hp)
  simpa only [wheelReciprocalMass, mul_div_assoc] using
    mul_le_mul_of_nonneg_left h (wheelMultiplier_nonneg a N)

theorem wheelDensityTruncation_error_le_exponential (a N r : ℕ) :
    |wheelDensityTruncation a N r - wheelLocalFactor a N| ≤
      wheelMultiplier a N * Real.exp (2*wheelReciprocalMass a N) / (2 : ℝ)^(r+1) := by
  rw [wheelDensityTruncation, wheelLocalFactor_eq_densityProduct, ← mul_sub,
    abs_mul, abs_of_nonneg (wheelMultiplier_nonneg a N)]
  have h := weightedBonferroni_error_le_exponential (wheelDensityPrimes a N)
    wheelDensityParameter r (fun p hp => wheelDensityParameter_mem_unitInterval a N p hp)
  simpa only [wheelReciprocalMass, mul_div_assoc] using
    mul_le_mul_of_nonneg_left h (wheelMultiplier_nonneg a N)

/-- The reciprocal mass is bounded by the full integer harmonic sum after
the injection `p ↦ p-1`, and hence by `1 + log ⌊w⌋`. -/
theorem wheelReciprocalMass_le_one_add_log_floor (a N : ℕ) :
    wheelReciprocalMass a N ≤ 1 + Real.log (⌊wheelLimit a N⌋₊ : ℝ) := by
  classical
  let P := wheelDensityPrimes a N
  let H := ⌊wheelLimit a N⌋₊
  have hp2 (p : ℕ) (hp : p ∈ P) : 2 ≤ p :=
    (prime_of_mem_wheelPrimes a N p (Finset.mem_filter.mp hp).1).two_le
  have hpH (p : ℕ) (hp : p ∈ P) : p ≤ H :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
  have hinj : Set.InjOn (fun p : ℕ => p-1) (↑P : Set ℕ) := by
    intro p hp q hq heq
    change p-1 = q-1 at heq
    have := hp2 p hp
    have := hp2 q hq
    omega
  have hsub : P.image (fun p : ℕ => (p-1 : ℕ)) ⊆ Finset.Icc 1 H := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_Icc.mpr ⟨by have := hp2 p hp; omega,
      (Nat.sub_le p 1).trans (hpH p hp)⟩
  calc
    wheelReciprocalMass a N = ∑ q ∈ P.image (fun p : ℕ => (p-1 : ℕ)), 1/(q : ℝ) := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Nat.cast_sub (by have := hp2 p hp; omega), Nat.cast_one]
      rfl
    _ ≤ ∑ q ∈ Finset.Icc 1 H, 1/(q : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro q _ _
      exact div_nonneg zero_le_one (Nat.cast_nonneg q)
    _ = (harmonic H : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
    _ ≤ _ := harmonic_le_one_add_log H

end GoldbachChowla
