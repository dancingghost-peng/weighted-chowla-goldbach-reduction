import TypeIIDefects.ArithmeticKernel
import TypeIIDefects.FiniteDefects
import TypeIIDefects.WeightedProjection
import Mathlib.Tactic

/-!
# Finite interfaces for the actual signed Type II kernel

The source and the truncated Mangoldt coefficient are the actual arithmetic
objects. Support-count and outer-prime estimates remain explicit premises.
No asymptotic sieve theorem or complete reflected-core budget is asserted here.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.TypeIIDefects

def actualSignedTypeIIInner (s : Shell) (N p V : ℕ)
    (ds vs : Finset ℕ) : ℝ :=
  ∑ z ∈ TypeIIBox ds vs, muR z.1 * rawTypeIIEntry s N p V z.1 z.2

def actualSignedTypeIIBox (s : Shell) (N V : ℕ)
    (ps ds vs : Finset ℕ) : ℝ :=
  (∑ p ∈ ps, Real.log (p : ℝ) * actualSignedTypeIIInner s N p V ds vs) /
    Real.log (N : ℝ)

theorem muR_abs_le_one (d : ℕ) : |muR d| ≤ 1 := by
  unfold muR
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)

theorem rawTypeIIEntry_zero_off_support (s : Shell) (N p V : ℕ)
    (ds vs : Finset ℕ) (z : ℕ × ℕ) (hz : z ∈ TypeIIBox ds vs)
    (hn : z ∉ actualTypeIISupport s N p V ds vs) :
    rawTypeIIEntry s N p V z.1 z.2 = 0 := by
  by_contra h
  exact hn ((mem_actualTypeIISupport s N p V ds vs z).2 ⟨hz, h⟩)

theorem actualTypeIISupport_rough (s : Shell) (N p V : ℕ)
    (ds vs : Finset ℕ) (z : ℕ × ℕ)
    (hz : z ∈ actualTypeIISupport s N p V ds vs) :
    AllPrimeFactorsRough (N - p * z.1 * z.2) :=
  actualSource_nonzero_rough s N (N - p * z.1 * z.2)
    (rawTypeIIEntry_nonzero_source s N p V z.1 z.2
      ((mem_actualTypeIISupport s N p V ds vs z).1 hz).2)

def modelTypeIIInner (V : ℕ) (ds vs : Finset ℕ) (model : ℕ → ℝ) : ℝ :=
  ∑ z ∈ TypeIIBox ds vs, muR z.1 *
    (truncatedMangoldt V z.2 / Real.log ((z.1 * z.2 : ℕ) : ℝ)) *
      model (z.1 * z.2)

def residualTypeIIInner (s : Shell) (N p V : ℕ)
    (ds vs : Finset ℕ) (model : ℕ → ℝ) : ℝ :=
  ∑ z ∈ TypeIIBox ds vs, muR z.1 *
    (truncatedMangoldt V z.2 / Real.log ((z.1 * z.2 : ℕ) : ℝ)) *
      (actualSource s N (N - p * z.1 * z.2) - model (z.1 * z.2))

/-- Only a finite decomposition: no cancellation of the model is assumed. -/
theorem actualSignedTypeIIInner_model_residual (s : Shell) (N p V : ℕ)
    (ds vs : Finset ℕ) (model : ℕ → ℝ) :
    actualSignedTypeIIInner s N p V ds vs =
      modelTypeIIInner V ds vs model + residualTypeIIInner s N p V ds vs model := by
  unfold actualSignedTypeIIInner modelTypeIIInner residualTypeIIInner
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  unfold rawTypeIIEntry
  ring

/-- Exact Cauchy defect for the actual source, not an arbitrary replacement. -/
theorem actualSignedTypeIIInner_support_identity (s : Shell) (N p V : ℕ)
    (ds vs : Finset ℕ) :
    (actualSignedTypeIIInner s N p V ds vs) ^ 2 =
      (∑ z ∈ actualTypeIISupport s N p V ds vs, (muR z.1) ^ 2) *
        (∑ z ∈ actualTypeIISupport s N p V ds vs,
          (rawTypeIIEntry s N p V z.1 z.2) ^ 2) -
      (1 / 2 : ℝ) *
        (∑ z ∈ actualTypeIISupport s N p V ds vs,
          ∑ w ∈ actualTypeIISupport s N p V ds vs,
            (muR z.1 * rawTypeIIEntry s N p V w.1 w.2 -
              muR w.1 * rawTypeIIEntry s N p V z.1 z.2) ^ 2) := by
  exact support_lagrange_identity
    (actualTypeIISupport s N p V ds vs) (TypeIIBox ds vs)
    (fun z => muR z.1) (fun z => rawTypeIIEntry s N p V z.1 z.2)
    (actualTypeIISupport_subset s N p V ds vs)
    (fun z hz hn => rawTypeIIEntry_zero_off_support s N p V ds vs z hz hn)

theorem actualSignedTypeIIInner_abs_le_support_card (s : Shell) (N p V : ℕ)
    (ds vs : Finset ℕ)
    (hprod : ∀ z ∈ TypeIIBox ds vs, 1 < z.1 * z.2 ∧ z.2 ≤ z.1 * z.2) :
    |actualSignedTypeIIInner s N p V ds vs| ≤
      (actualTypeIISupport s N p V ds vs).card *
        (Real.log (N : ℝ) * actualSourceHeight) := by
  have h := abs_sum_mul_le_card_mul_of_support
    (actualTypeIISupport s N p V ds vs) (TypeIIBox ds vs)
    (fun z => muR z.1) (fun z => rawTypeIIEntry s N p V z.1 z.2)
    1 (Real.log (N : ℝ) * actualSourceHeight)
    (actualTypeIISupport_subset s N p V ds vs)
    (fun z hz hn => rawTypeIIEntry_zero_off_support s N p V ds vs z hz hn)
    (fun z _ => muR_abs_le_one z.1)
    (by
      intro z hz
      obtain ⟨h1, h2⟩ := hprod z (actualTypeIISupport_subset s N p V ds vs hz)
      exact rawTypeIIEntry_abs_le_uniform s N p V z.1 z.2 h1 h2)
  simpa [actualSignedTypeIIInner] using h

theorem actualSignedTypeIIBox_abs_le_of_inner_bound (s : Shell) (N V : ℕ)
    (ps ds vs : Finset ℕ) (B : ℝ) (hN : 1 < N)
    (hinner : ∀ p ∈ ps, |actualSignedTypeIIInner s N p V ds vs| ≤ B) :
    |actualSignedTypeIIBox s N V ps ds vs| ≤
      (∑ p ∈ ps, Real.log (p : ℝ)) * B / Real.log (N : ℝ) := by
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  unfold actualSignedTypeIIBox
  rw [abs_div, abs_of_pos hL]
  apply div_le_div_of_nonneg_right _ hL.le
  calc
    _ ≤ ∑ p ∈ ps, |Real.log (p : ℝ) * actualSignedTypeIIInner s N p V ds vs| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ p ∈ ps, Real.log (p : ℝ) * |actualSignedTypeIIInner s N p V ds vs| := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg p)]
    _ ≤ ∑ p ∈ ps, Real.log (p : ℝ) * B := by
      apply Finset.sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_left (hinner p hp) (Real.log_natCast_nonneg p)
    _ = _ := by rw [Finset.sum_mul]

/-- The finite main-scale implication. The sieve support-count estimate and
the outer-prime estimate are explicit hypotheses, rather than new axioms. -/
theorem actualSignedTypeIIBox_main_scale_of_support_count (s : Shell) (N V : ℕ)
    (ps ds vs : Finset ℕ) (Cp Cs P M H : ℝ) (hN : 1 < N)
    (hCs : 0 ≤ Cs) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hprod : ∀ z ∈ TypeIIBox ds vs, 1 < z.1 * z.2 ∧ z.2 ≤ z.1 * z.2)
    (hprimes : (∑ p ∈ ps, Real.log (p : ℝ)) ≤ Cp * P)
    (hcard : ∀ p ∈ ps, ((actualTypeIISupport s N p V ds vs).card : ℝ) ≤
      Cs * M * H / Real.log (N : ℝ)) :
    |actualSignedTypeIIBox s N V ps ds vs| ≤
      Cp * Cs * actualSourceHeight * (P * M * H) / Real.log (N : ℝ) := by
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hinner : ∀ p ∈ ps, |actualSignedTypeIIInner s N p V ds vs| ≤
      Cs * M * H * actualSourceHeight := by
    intro p hp
    calc
      _ ≤ ((actualTypeIISupport s N p V ds vs).card : ℝ) *
          (Real.log (N : ℝ) * actualSourceHeight) :=
        actualSignedTypeIIInner_abs_le_support_card s N p V ds vs hprod
      _ ≤ (Cs * M * H / Real.log (N : ℝ)) *
          (Real.log (N : ℝ) * actualSourceHeight) :=
        mul_le_mul_of_nonneg_right (hcard p hp)
          (mul_nonneg hL.le actualSourceHeight_nonneg)
      _ = _ := by field_simp
  calc
    _ ≤ (∑ p ∈ ps, Real.log (p : ℝ)) *
        (Cs * M * H * actualSourceHeight) / Real.log (N : ℝ) :=
      actualSignedTypeIIBox_abs_le_of_inner_bound s N V ps ds vs _ hN hinner
    _ ≤ (Cp * P) * (Cs * M * H * actualSourceHeight) / Real.log (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ hL.le
      exact mul_le_mul_of_nonneg_right hprimes
        (mul_nonneg (mul_nonneg (mul_nonneg hCs hM) hH) actualSourceHeight_nonneg)
    _ = _ := by ring

def actualSamplingWeight (V : ℕ) (z : ℕ × ℕ) : ℝ :=
  (truncatedMangoldt V z.2 / Real.log ((z.1 * z.2 : ℕ) : ℝ)) ^ 2

def actualReflectedSource (s : Shell) (N p : ℕ) (z : ℕ × ℕ) : ℝ :=
  actualSource s N (N - p * z.1 * z.2)

def actualWeightedCellCenter (s : Shell) (N p V : ℕ)
    (cell : Finset (ℕ × ℕ)) : ℝ :=
  weightedMean cell (actualSamplingWeight V) (actualReflectedSource s N p)

theorem actualSamplingWeight_nonneg (V : ℕ) (z : ℕ × ℕ) :
    0 ≤ actualSamplingWeight V z := sq_nonneg _

theorem actualWeightedCellCenter_pythagoras (s : Shell) (N p V : ℕ)
    (cell : Finset (ℕ × ℕ)) (c : ℝ) :
    weightedSqError cell (actualSamplingWeight V) (actualReflectedSource s N p) c =
      weightedSqError cell (actualSamplingWeight V) (actualReflectedSource s N p)
        (actualWeightedCellCenter s N p V cell) +
      weightTotal cell (actualSamplingWeight V) *
        (c - actualWeightedCellCenter s N p V cell) ^ 2 :=
  weighted_pythagoras cell _ _ c (fun z _ => actualSamplingWeight_nonneg V z)

theorem actualWeightedCellCenter_minimizes (s : Shell) (N p V : ℕ)
    (cell : Finset (ℕ × ℕ)) (c : ℝ) :
    weightedSqError cell (actualSamplingWeight V) (actualReflectedSource s N p)
      (actualWeightedCellCenter s N p V cell) ≤
    weightedSqError cell (actualSamplingWeight V) (actualReflectedSource s N p) c :=
  weightedMean_minimizes cell _ _ c (fun z _ => actualSamplingWeight_nonneg V z)

theorem actualReflectedSource_abs_le (s : Shell) (N p : ℕ) (z : ℕ × ℕ) :
    |actualReflectedSource s N p z| ≤ Real.log (N : ℝ) * actualSourceHeight := by
  unfold actualReflectedSource
  by_cases h : N - p * z.1 * z.2 ∈ Finset.Ico 1 N
  · exact actualSource_abs_le_uniform_log_target s N (N - p * z.1 * z.2) h
  · rw [actualSource_eq_zero_outside_range s N (N - p * z.1 * z.2) h, abs_zero]
    exact mul_nonneg (Real.log_natCast_nonneg N) actualSourceHeight_nonneg

theorem actualWeightedCellCenter_abs_le (s : Shell) (N p V : ℕ)
    (cell : Finset (ℕ × ℕ)) :
    |actualWeightedCellCenter s N p V cell| ≤ Real.log (N : ℝ) * actualSourceHeight :=
  weightedMean_abs_le cell _ _ _
    (fun z _ => actualSamplingWeight_nonneg V z)
    (mul_nonneg (Real.log_natCast_nonneg N) actualSourceHeight_nonneg)
    (fun z _ => actualReflectedSource_abs_le s N p z)

#print axioms actualSignedTypeIIInner_support_identity
#print axioms actualSignedTypeIIInner_abs_le_support_card
#print axioms actualSignedTypeIIBox_main_scale_of_support_count
#print axioms actualWeightedCellCenter_pythagoras
#print axioms actualWeightedCellCenter_minimizes
#print axioms actualWeightedCellCenter_abs_le

end GoldbachChowla.TypeIIDefects
