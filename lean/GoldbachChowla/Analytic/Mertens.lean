import GoldbachChowla.Analytic.SmoothedMertens
import GoldbachChowla.Analytic.MoebiusUnsmoothing

/-! Mertens cancellation obtained by Perron inversion, an actual zero-free
strip bound for inverse zeta, contour optimization, and elementary unsmoothing. -/
set_option autoImplicit false
noncomputable section
open Set Filter Complex Real MeasureTheory
open scoped BigOperators

namespace GoldbachChowla

theorem moebiusSharpSum_eq_sum_Icc {X : ℝ} (hX : 0 ≤ X) :
    moebiusSharpSum X = ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.moebius n : ℂ) := by
  unfold moebiusSharpSum
  calc
    _ = ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        if (n : ℝ) ≤ X then (ArithmeticFunction.moebius n : ℂ) else 0 := by
      apply tsum_eq_sum
      intro n hn
      by_cases hn0 : n = 0
      · simp [hn0]
      · have hnX : ¬(n : ℝ) ≤ X := by
          intro hnn
          exact hn (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn0,Nat.le_floor hnn⟩)
        simp [hnX]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [ite_eq_left ((Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hX))]

theorem moebiusMertens :
    ∃ d > 0, ∃ C > 0, ∀ᶠ X : ℝ in atTop,
      ‖moebiusSharpSum X‖ ≤ C*X*Real.exp (-d*moebiusContourScale X) := by
  obtain ⟨c,hc,d,hd,C,hC,hsm⟩ := canonicalSmoothedMertens
  let d' : ℝ := min d (c/2)
  have hd' : 0 < d' := lt_min hd (by positivity)
  have hdd : d' ≤ d := min_le_left _ _
  have hdc : d' ≤ c/2 := min_le_right _ _
  have hinf : Tendsto (fun X : ℝ => X*Real.exp (-d'*moebiusContourScale X)) atTop atTop :=
    x_ε_to_inf d' (by norm_num : (1 : ℝ)/10 < 1)
  refine ⟨d',hd',C+4,by positivity,?_⟩
  filter_upwards [hsm,moebiusContour_admissible_eventually c hc,
    hinf.eventually_ge_atTop 1] with X hsmX hadm hlarge
  have hscale : 0 ≤ moebiusContourScale X := by
    unfold moebiusContourScale
    exact Real.rpow_nonneg (Real.log_nonneg (by linarith [hadm.1])) _
  have hX : 0 < X := by linarith [hadm.1]
  have hde : Real.exp (-d*moebiusContourScale X) ≤
      Real.exp (-d'*moebiusContourScale X) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hce : moebiusContourEpsilon c X ≤ Real.exp (-d'*moebiusContourScale X) := by
    unfold moebiusContourEpsilon
    apply Real.exp_le_exp.mpr
    nlinarith
  have hu := moebiusSmoothedSum_unsmoothing BombieriVinogradov.smoothingWeight_nonneg
    BombieriVinogradov.smoothingWeight_support BombieriVinogradov.smoothingWeight_mass_one
    hX hadm.2.1.1 hadm.2.1.2
  have htri : ‖moebiusSharpSum X‖ ≤
      ‖moebiusSmoothedSum BombieriVinogradov.smoothingWeight (moebiusContourEpsilon c X) X‖ +
      ‖moebiusSmoothedSum BombieriVinogradov.smoothingWeight (moebiusContourEpsilon c X) X -
        moebiusSharpSum X‖ := by
    exact norm_le_insert
      (moebiusSmoothedSum BombieriVinogradov.smoothingWeight (moebiusContourEpsilon c X) X)
      (moebiusSharpSum X)
  have hsm' := hsmX.trans (mul_le_mul_of_nonneg_left hde (show 0 ≤ C*X by positivity))
  have hu' : 3*moebiusContourEpsilon c X*X+1 ≤
      4*X*Real.exp (-d'*moebiusContourScale X) := by
    have hcc := mul_le_mul_of_nonneg_left hce (show 0 ≤ 3*X by positivity)
    nlinarith
  calc
    _ ≤ ‖moebiusSmoothedSum BombieriVinogradov.smoothingWeight (moebiusContourEpsilon c X) X‖ +
      ‖moebiusSmoothedSum BombieriVinogradov.smoothingWeight (moebiusContourEpsilon c X) X -
        moebiusSharpSum X‖ := htri
    _ ≤ C*X*Real.exp (-d'*moebiusContourScale X) + 4*X*Real.exp (-d'*moebiusContourScale X) :=
      add_le_add hsm' (hu.trans hu')
    _ = _ := by ring

theorem moebiusMertens_finite :
    ∃ d > 0, ∃ C > 0, ∀ᶠ X : ℝ in atTop,
      ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.moebius n : ℂ)‖ ≤
        C*X*Real.exp (-d*(Real.log X)^((1 : ℝ)/10)) := by
  obtain ⟨d,hd,C,hC,hbound⟩ := moebiusMertens
  refine ⟨d,hd,C,hC,?_⟩
  filter_upwards [hbound,eventually_ge_atTop (0 : ℝ)] with X hX hX0
  simpa only [moebiusSharpSum_eq_sum_Icc hX0,moebiusContourScale] using hX

theorem moebiusMertens_nat :
    ∃ d > 0, ∃ C > 0, ∀ᶠ N : ℕ in atTop,
      ‖∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ)‖ ≤
        C*(N : ℝ)*Real.exp (-d*(Real.log (N : ℝ))^((1 : ℝ)/10)) := by
  obtain ⟨d,hd,C,hC,hbound⟩ := moebiusMertens_finite
  refine ⟨d,hd,C,hC,?_⟩
  have hn := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually hbound
  simpa only [Nat.floor_natCast] using hn

end GoldbachChowla
