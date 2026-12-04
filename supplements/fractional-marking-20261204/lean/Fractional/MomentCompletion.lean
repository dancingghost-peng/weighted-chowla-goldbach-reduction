import Fractional.ConvolutionError
import Fractional.CorrectionSummability
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Completion of the literal denominator convolution using only one
absolute logarithmic moment. The moment is not yet estimated uniformly
by this file; no asymptotic denominator theorem is assumed. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.PublicSupplement.Fractional

def correctionAbsoluteMass (N : ℕ) : ℝ := ∑' d : ℕ, |twoRootCorrectionAF N d|
def correctionLogMass (N : ℕ) : ℝ :=
  ∑' d : ℕ, |twoRootCorrectionAF N d| * Real.log d

theorem twoRootSelbergDenominator_moment_error (N R : ℕ) (hN0 : N≠0)
    (hN : Even N) (hR : 1≤R)
    (hlog : Summable (fun d : ℕ => |twoRootCorrectionAF N d| * Real.log d)) :
    |twoRootSelbergDenominator N R-(Real.log R)^2/2*(singularSeries N)⁻¹|≤
      (2*Real.log R+1)*correctionAbsoluteMass N+Real.log R*correctionLogMass N := by
  let L := Real.log (R : ℝ)
  let c : ℕ→ℝ := fun d => twoRootCorrectionAF N d
  let b : ℕ→ℝ := fun d => if d∈Finset.Icc 1 R then
    c d*reciprocalTauPrefix ⌊(R : ℝ)/(d : ℝ)⌋₊ else 0
  have hL : 0≤L := Real.log_nonneg (by exact_mod_cast hR)
  have hb : HasSum b (twoRootSelbergDenominator N R) := by
    have hh : HasSum b (∑ d∈Finset.Icc 1 R,b d) := by
      apply hasSum_sum_of_ne_finset_zero
      intro d hd
      simp only [b,ite_eq_right hd]
    convert hh using 1
    rw [twoRootSelbergDenominator_convolution N R (by omega)]
    apply Finset.sum_congr rfl
    intro d hd
    simp only [b,ite_eq_left hd,reciprocalTauPrefix,c]
  have hc : HasSum c (singularSeries N)⁻¹ := twoRootCorrection_hasSum N hN0 hN
  have he := hb.sub (hc.mul_left (L^2/2))
  have habs : Summable (fun d => |c d|) :=
    (twoRootCorrection_absolute_summable N hN0 hN).1
  have hm : HasSum (fun d => (2*L+1)*|c d|+L*(|c d| * Real.log d))
      ((2*L+1)*correctionAbsoluteMass N+L*correctionLogMass N) :=
    (habs.hasSum.mul_left (2*L+1)).add (hlog.hasSum.mul_left L)
  have hbound : ∀ d : ℕ, |b d-(L^2/2)*c d|≤(2*L+1)*|c d|+L*(|c d| * Real.log d) := by
    intro d
    by_cases hd : d∈Finset.Icc 1 R
    · simp only [b,ite_eq_left hd]
      rw [show c d*reciprocalTauPrefix ⌊(R : ℝ)/(d : ℝ)⌋₊-(L^2/2)*c d=
          c d*(reciprocalTauPrefix ⌊(R : ℝ)/(d : ℝ)⌋₊-L^2/2) by ring,abs_mul]
      have hh := mul_le_mul_of_nonneg_left (reciprocalTau_scaled_error hR hd) (abs_nonneg (c d))
      dsimp [L] at *
      nlinarith only [hh]
    · simp only [b,ite_eq_right hd,zero_sub,abs_neg,abs_mul]
      rw [abs_of_nonneg (by positivity : 0≤L^2/2)]
      by_cases hd0 : d=0
      · subst d
        simp [c]
      · have hdR : R<d := by
          simp only [Finset.mem_Icc,not_and_or,not_le] at hd
          omega
        have hdp : (0 : ℝ)<d := by exact_mod_cast Nat.pos_of_ne_zero hd0
        have hdl : L≤Real.log d := Real.log_le_log
          (by exact_mod_cast (show 0<R by omega)) (by exact_mod_cast hdR.le)
        have hprod := mul_le_mul_of_nonneg_left hdl hL
        have hle : L^2/2≤2*L+1+L*Real.log d := by nlinarith
        have hh := mul_le_mul_of_nonneg_right hle (abs_nonneg (c d))
        nlinarith only [hh]
  have hfinal := he.norm_le_of_bounded hm (fun d => by
    simpa only [Real.norm_eq_abs] using hbound d)
  simpa only [Real.norm_eq_abs,L] using hfinal

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.twoRootSelbergDenominator_moment_error
