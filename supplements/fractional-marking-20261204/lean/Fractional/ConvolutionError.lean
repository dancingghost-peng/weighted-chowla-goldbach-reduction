import Fractional.ReciprocalTau

/-! An explicit error bound for the literal Selberg convolution. The finite
theorem has no asymptotic hypothesis. It reduces the analytic completion to
absolute zeroth and first logarithmic moments, rather than a varying-power
moment. This file does not assert those moments are uniform in N. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.PublicSupplement.Fractional

theorem reciprocalTauPrefix_real_error {x : ℝ} (hx : 1≤x) :
    |reciprocalTauPrefix ⌊x⌋₊-(Real.log x)^2/2|≤2*Real.log x+1 := by
  have hn : 1≤⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
  have hnR : (1 : ℝ)≤⌊x⌋₊ := by exact_mod_cast hn
  have hnp : (0 : ℝ)<⌊x⌋₊ := by linarith
  have hxp : 0<x := by linarith
  have hfl := Nat.floor_le (show 0≤x by linarith)
  have hlt := Nat.lt_floor_add_one x
  have hlog0 := Real.log_nonneg hx
  have hnlog0 := Real.log_nonneg hnR
  have hnlog : Real.log (⌊x⌋₊ : ℝ)≤Real.log x := Real.log_le_log hnp hfl
  have hlog2 : Real.log (2 : ℝ)≤1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)
    norm_num at h
    exact h
  have hgap : Real.log x≤Real.log (⌊x⌋₊ : ℝ)+1 := by
    calc
      _ ≤Real.log (2*(⌊x⌋₊ : ℝ)) := Real.log_le_log hxp (by linarith)
      _ =Real.log 2+Real.log (⌊x⌋₊ : ℝ) := Real.log_mul (by norm_num) hnp.ne'
      _ ≤_ := by linarith
  have hsq : (Real.log x)^2-(Real.log (⌊x⌋₊ : ℝ))^2≤2*Real.log x := by
    have hm := mul_le_mul (show Real.log x-Real.log (⌊x⌋₊ : ℝ)≤1 by linarith)
      (show Real.log x+Real.log (⌊x⌋₊ : ℝ)≤2*Real.log x by linarith)
      (by linarith : 0≤Real.log x+Real.log (⌊x⌋₊ : ℝ)) (by norm_num : (0 : ℝ)≤1)
    nlinarith
  have hnat := reciprocalTauPrefix_sharp_bounds ⌊x⌋₊ hn
  rw [abs_le]
  constructor
  · nlinarith [hnat.1]
  · have hs : (Real.log (⌊x⌋₊ : ℝ))^2≤(Real.log x)^2 :=
      pow_le_pow_left₀ hnlog0 hnlog 2
    nlinarith [hnat.2]

theorem reciprocalTau_scaled_error {R d : ℕ} (hR : 1≤R)
    (hd : d∈Finset.Icc 1 R) :
    |reciprocalTauPrefix ⌊(R : ℝ)/(d : ℝ)⌋₊-(Real.log R)^2/2|≤
      2*Real.log R+1+Real.log R*Real.log d := by
  have hd' := Finset.mem_Icc.mp hd
  have hdpos : (0 : ℝ)<d := by exact_mod_cast hd'.1
  have hRpos : (0 : ℝ)<R := by exact_mod_cast (show 0<R by omega)
  have hratio : (1 : ℝ)≤(R : ℝ)/(d : ℝ) :=
    (one_le_div hdpos).mpr (by exact_mod_cast hd'.2)
  have hh := reciprocalTauPrefix_real_error hratio
  have heq := Real.log_div hRpos.ne' hdpos.ne'
  have hL := Real.log_nonneg (show (1 : ℝ)≤R by exact_mod_cast hR)
  have hdL := Real.log_natCast_nonneg d
  have hdle : Real.log d≤Real.log R :=
    Real.log_le_log hdpos (by exact_mod_cast hd'.2)
  have hquad : (Real.log R-Real.log d)^2≤(Real.log R)^2 := by
    have hs := mul_nonneg hdL (show 0≤2*Real.log R-Real.log d by linarith)
    nlinarith
  rw [heq,abs_le] at hh
  rw [abs_le]
  constructor
  · nlinarith [hh.1,sq_nonneg (Real.log d)]
  · have hprod := mul_nonneg hL hdL
    nlinarith [hh.2]

def correctionPrefix (N R : ℕ) : ℝ :=
  ∑ d∈Finset.Icc 1 R, twoRootCorrectionAF N d

def correctionAbsPrefix (N R : ℕ) : ℝ :=
  ∑ d∈Finset.Icc 1 R, |twoRootCorrectionAF N d|

def correctionLogPrefix (N R : ℕ) : ℝ :=
  ∑ d∈Finset.Icc 1 R, |twoRootCorrectionAF N d| * Real.log d

theorem twoRootSelbergDenominator_prefix_error (N R : ℕ) (hR : 1≤R) :
    |twoRootSelbergDenominator N R-(Real.log R)^2/2*correctionPrefix N R|≤
      (2*Real.log R+1)*correctionAbsPrefix N R+
        Real.log R*correctionLogPrefix N R := by
  rw [twoRootSelbergDenominator_convolution N R (by omega)]
  unfold correctionPrefix correctionAbsPrefix correctionLogPrefix
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  calc
    _ ≤∑ d∈Finset.Icc 1 R,
        |twoRootCorrectionAF N d| * (2*Real.log R+1+Real.log R*Real.log d) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro d hd
      change |twoRootCorrectionAF N d*reciprocalTauPrefix ⌊(R : ℝ)/(d : ℝ)⌋₊-
        (Real.log R)^2/2*twoRootCorrectionAF N d|≤_
      rw [show twoRootCorrectionAF N d*reciprocalTauPrefix ⌊(R : ℝ)/(d : ℝ)⌋₊-
          (Real.log R)^2/2*twoRootCorrectionAF N d=
          twoRootCorrectionAF N d*(reciprocalTauPrefix ⌊(R : ℝ)/(d : ℝ)⌋₊-
            (Real.log R)^2/2) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_left (reciprocalTau_scaled_error hR hd) (abs_nonneg _)
    _ =_ := by
      simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
      apply congrArg₂ (·+·)
      · rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro d hd
        ring
      · apply Finset.sum_congr rfl
        intro d hd
        ring

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.reciprocalTauPrefix_real_error
#print axioms GoldbachChowla.PublicSupplement.Fractional.twoRootSelbergDenominator_prefix_error
