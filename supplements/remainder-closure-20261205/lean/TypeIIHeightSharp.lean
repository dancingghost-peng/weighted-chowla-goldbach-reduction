import SourceHeightSharp
import TypeIIDefects.ActualSupportAsymptotic

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
open scoped BigOperators Classical
open Filter
namespace GoldbachChowla.TypeIIDefects

theorem rawTypeIIEntry_abs_le_uniform_of_range_sharp (s : Shell) (N p V d v : ℕ)
    (hprod : 1 < d * v) (hle : v ≤ d * v)
    (hrange : N - p * d * v ∈ Finset.Ico 1 N) :
    |rawTypeIIEntry s N p V d v| ≤ Real.log (N : ℝ) * sharpSourceHeight := by
  exact (rawTypeIIEntry_abs_le_source s N p V d v hprod hle).trans
    (actualSource_abs_le_sharp_log_target s N (N - p * d * v) hrange)

theorem rawTypeIIEntry_abs_le_uniform_sharp (s : Shell) (N p V d v : ℕ)
    (hprod : 1 < d * v) (hle : v ≤ d * v) :
    |rawTypeIIEntry s N p V d v| ≤ Real.log (N : ℝ) * sharpSourceHeight := by
  by_cases h : rawTypeIIEntry s N p V d v = 0
  · rw [h, abs_zero]
    exact mul_nonneg (Real.log_natCast_nonneg N) sharpSourceHeight_nonneg
  · exact rawTypeIIEntry_abs_le_uniform_of_range_sharp s N p V d v hprod hle
      (rawTypeIIEntry_nonzero_range s N p V d v h)

theorem actualSignedTypeIIInner_abs_le_support_card_sharp (s : Shell) (N p V : ℕ)
    (ds vs : Finset ℕ)
    (hprod : ∀ z ∈ TypeIIBox ds vs, 1 < z.1 * z.2 ∧ z.2 ≤ z.1 * z.2) :
    |actualSignedTypeIIInner s N p V ds vs| ≤
      (actualTypeIISupport s N p V ds vs).card *
        (Real.log (N : ℝ) * sharpSourceHeight) := by
  have h := abs_sum_mul_le_card_mul_of_support
    (actualTypeIISupport s N p V ds vs) (TypeIIBox ds vs)
    (fun z => muR z.1) (fun z => rawTypeIIEntry s N p V z.1 z.2)
    1 (Real.log (N : ℝ) * sharpSourceHeight)
    (actualTypeIISupport_subset s N p V ds vs)
    (fun z hz hn => rawTypeIIEntry_zero_off_support s N p V ds vs z hz hn)
    (fun z _ => muR_abs_le_one z.1)
    (by
      intro z hz
      obtain ⟨h1, h2⟩ := hprod z (actualTypeIISupport_subset s N p V ds vs hz)
      exact rawTypeIIEntry_abs_le_uniform_sharp s N p V z.1 z.2 h1 h2)
  simpa [actualSignedTypeIIInner] using h

theorem actualSignedTypeIIBox_main_scale_of_support_count_sharp (s : Shell) (N V : ℕ)
    (ps ds vs : Finset ℕ) (Cp Cs P M H : ℝ) (hN : 1 < N)
    (hCs : 0 ≤ Cs) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hprod : ∀ z ∈ TypeIIBox ds vs, 1 < z.1 * z.2 ∧ z.2 ≤ z.1 * z.2)
    (hprimes : (∑ p ∈ ps, Real.log (p : ℝ)) ≤ Cp * P)
    (hcard : ∀ p ∈ ps, ((actualTypeIISupport s N p V ds vs).card : ℝ) ≤
      Cs * M * H / Real.log (N : ℝ)) :
    |actualSignedTypeIIBox s N V ps ds vs| ≤
      Cp * Cs * sharpSourceHeight * (P * M * H) / Real.log (N : ℝ) := by
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hinner : ∀ p ∈ ps, |actualSignedTypeIIInner s N p V ds vs| ≤
      Cs * M * H * sharpSourceHeight := by
    intro p hp
    calc
      _ ≤ ((actualTypeIISupport s N p V ds vs).card : ℝ) *
          (Real.log (N : ℝ) * sharpSourceHeight) :=
        actualSignedTypeIIInner_abs_le_support_card_sharp s N p V ds vs hprod
      _ ≤ (Cs * M * H / Real.log (N : ℝ)) *
          (Real.log (N : ℝ) * sharpSourceHeight) :=
        mul_le_mul_of_nonneg_right (hcard p hp)
          (mul_nonneg hL.le sharpSourceHeight_nonneg)
      _ = _ := by field_simp
  calc
    _ ≤ (∑ p ∈ ps, Real.log (p : ℝ)) *
        (Cs * M * H * sharpSourceHeight) / Real.log (N : ℝ) :=
      actualSignedTypeIIBox_abs_le_of_inner_bound s N V ps ds vs _ hN hinner
    _ ≤ (Cp * P) * (Cs * M * H * sharpSourceHeight) / Real.log (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ hL.le
      exact mul_le_mul_of_nonneg_right hprimes
        (mul_nonneg (mul_nonneg (mul_nonneg hCs hM) hH) sharpSourceHeight_nonneg)
    _ = _ := by ring

theorem actualSignedTypeIIBox_uniform_main_scale_sharp (s : Shell) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ P M H V : ℕ, 1 ≤ M →
      ε * Real.log N ≤ Real.log H →
      |actualSignedTypeIIBox s N V (typeIIDyadicPrimes P)
        (Finset.Ico M (2*M)) (Finset.Ico H (2*H))| ≤
      6 * oneRootRectangleConstant ε * sharpSourceHeight *
        ((P : ℝ) * M * H) / Real.log N := by
  filter_upwards [actualTypeIISupport_uniform_card s ε hε] with N hall
  obtain ⟨hN, hcard⟩ := hall
  intro P M H V hM hH
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hHtwo : 2 ≤ H := by
    by_contra hh
    have hz : H = 0 ∨ H = 1 := by omega
    rcases hz with hz | hz <;> simp only [hz, Nat.cast_zero, Nat.cast_one,
      Real.log_zero, Real.log_one] at hH <;>
      exact (not_le_of_gt (mul_pos hε hL)) hH
  apply actualSignedTypeIIBox_main_scale_of_support_count_sharp s N V
    (typeIIDyadicPrimes P) (Finset.Ico M (2*M)) (Finset.Ico H (2*H))
    6 (oneRootRectangleConstant ε) P M H hN
  · unfold oneRootRectangleConstant
    have hγ := oneRootScheduleExponent_pos ε hε
    positivity
  · positivity
  · positivity
  · intro z hz
    change z ∈ Finset.Ico M (2*M) ×ˢ Finset.Ico H (2*H) at hz
    obtain ⟨hd, hv⟩ := Finset.mem_product.mp hz
    have hdpos : 0 < z.1 := by have := (Finset.mem_Ico.mp hd).1; omega
    have hvpos : 1 < z.2 := by have := (Finset.mem_Ico.mp hv).1; omega
    have hle : z.2 ≤ z.1*z.2 := Nat.le_mul_of_pos_left _ hdpos
    exact ⟨hvpos.trans_le hle, hle⟩
  · exact typeIIDyadicPrimes_log_sum_le P
  · intro p hp
    exact hcard p V M H (Finset.mem_filter.mp hp).2 hM hH

theorem actualReflectedSource_abs_le_sharp (s : Shell) (N p : ℕ) (z : ℕ × ℕ) :
    |actualReflectedSource s N p z| ≤ Real.log (N : ℝ) * sharpSourceHeight := by
  unfold actualReflectedSource
  by_cases h : N - p * z.1 * z.2 ∈ Finset.Ico 1 N
  · exact actualSource_abs_le_sharp_log_target s N (N - p * z.1 * z.2) h
  · rw [actualSource_eq_zero_outside_range s N (N - p * z.1 * z.2) h, abs_zero]
    exact mul_nonneg (Real.log_natCast_nonneg N) sharpSourceHeight_nonneg

theorem actualWeightedCellCenter_abs_le_sharp (s : Shell) (N p V : ℕ)
    (cell : Finset (ℕ × ℕ)) :
    |actualWeightedCellCenter s N p V cell| ≤ Real.log (N : ℝ) * sharpSourceHeight :=
  weightedMean_abs_le cell _ _ _
    (fun z _ => actualSamplingWeight_nonneg V z)
    (mul_nonneg (Real.log_natCast_nonneg N) sharpSourceHeight_nonneg)
    (fun z _ => actualReflectedSource_abs_le_sharp s N p z)

theorem actualSignedTypeIIInner_abs_le_original_source_mass (s : Shell)
    (N p V : ℕ) (ds vs : Finset ℕ)
    (hprod : ∀ z ∈ TypeIIBox ds vs, 1 < z.1 * z.2 ∧ z.2 ≤ z.1 * z.2) :
    |actualSignedTypeIIInner s N p V ds vs| ≤
      ∑ z ∈ TypeIIBox ds vs, |actualSource s N (N-p*z.1*z.2)| := by
  unfold actualSignedTypeIIInner
  calc
    _ ≤ ∑ z ∈ TypeIIBox ds vs, |muR z.1 * rawTypeIIEntry s N p V z.1 z.2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨h1,h2⟩ := hprod z hz
      rw [abs_mul]
      calc
        _ ≤ 1 * |actualSource s N (N-p*z.1*z.2)| :=
          mul_le_mul (muR_abs_le_one z.1)
            (rawTypeIIEntry_abs_le_source s N p V z.1 z.2 h1 h2)
            (abs_nonneg _) (by norm_num)
        _ = _ := one_mul _

#print axioms actualSignedTypeIIBox_uniform_main_scale_sharp
#print axioms actualSignedTypeIIInner_abs_le_original_source_mass
end GoldbachChowla.TypeIIDefects
