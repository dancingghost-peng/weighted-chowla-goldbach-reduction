import GoldbachChowla.Analytic.SmoothedMertensBounds

/-! A bound for the actual smoothed Moebius sum, with the reciprocal-zeta
strip, rectangle shift, and all five contour estimates discharged. -/
set_option autoImplicit false
noncomputable section
open Set Function Filter Complex Real MeasureTheory

namespace GoldbachChowla

theorem norm_five_contour_pieces (a b c d e : ℂ) :
    ‖a-b+c+d+e‖ ≤ ‖a‖+‖b‖+‖c‖+‖d‖+‖e‖ := by
  have h0 := norm_add_le (a-b+c+d) e
  have h1 := norm_add_le (a-b+c) d
  have h2 := norm_add_le (a-b) c
  have h3 := norm_sub_le a b
  linarith

theorem mertens_rightContour_rpow {X : ℝ} (hX : 1 < X) :
    X^(1+(Real.log X)⁻¹) = Real.exp 1*X := by
  rw [Real.rpow_add (by linarith : 0 < X), Real.rpow_one,
    Real.rpow_inv_log (by linarith) hX.ne', mul_comm]

/-- All quantities here are actual functions: there is no inverse-zeta
input or ordinary-error premise. The constants depend only on the smoothing. -/
theorem moebiusSmoothedSum_contour_bound {ν : ℝ → ℝ}
    (hν : ContDiff ℝ 1 ν) (hpos : ∀ x > 0, 0 ≤ ν x)
    (hsupp : support ν ⊆ Icc (1/2) 2)
    (hmass : ∫ x in Ioi (0 : ℝ), ν x/x = 1) :
    ∃ A ∈ Ioc (0 : ℝ) (1/2), ∃ C > 0,
      ∀ {X ε T : ℝ}, 3 < X → 0 < ε → ε < 1 → 4 ≤ T →
        ‖moebiusSmoothedSum ν ε X‖ ≤ C*(
          X*Real.log X/(ε*T) +
          X*(1+Real.log T)^10/(ε*T^2) +
          X^(1-A/(Real.log T)^9)*T*(1+Real.log T)^10/ε) := by
  obtain ⟨A,hA,CZ,hCZ,hstrip⟩ := exists_inverseZetaStrip
  obtain ⟨B1,hB1,hR⟩ := moebiusSmoothedPerron_right_bound hν hsupp
  obtain ⟨B2,hB2,hH⟩ := moebiusSmoothedPerron_horizontal_bound hν hsupp
  obtain ⟨B3,hB3,hL⟩ := moebiusSmoothedPerron_left_bound hν hsupp
  obtain ⟨CZ0,hCZ0,hZ0⟩ := ZetaNear1BndExact
  let K1 := 2*B1*CZ0*Real.exp 1
  let K2 := 4*B2*CZ*Real.exp 1
  let K3 := 8*B3*CZ
  have hK1 : 0 < K1 := by dsimp [K1]; positivity
  have hK2 : 0 < K2 := by dsimp [K2]; positivity
  have hK3 : 0 < K3 := by dsimp [K3]; positivity
  refine ⟨A,hA,K1+K2+K3,by positivity,?_⟩
  intro X ε T hX hε hε1 hT
  let σ : ℝ := 1+(Real.log X)⁻¹
  let β : ℝ := 1-A/(Real.log T)^9
  let P : ℝ := (1+Real.log T)^10
  have hlogX : 1 < Real.log X := logt_gt_one hX.le
  have hlogT : 1 < Real.log T := logt_gt_one (by linarith)
  have hσ : 1 < σ := by
    dsimp [σ]
    exact lt_add_of_pos_right 1 (inv_pos.mpr (by linarith))
  have hσ2 : σ ≤ 2 := by
    dsimp [σ]
    linarith [inv_lt_one_of_one_lt₀ hlogX]
  have hAdiv : A/(Real.log T)^9 ≤ 1/2 :=
    (div_le_self hA.1.le (one_le_pow₀ hlogT.le)).trans hA.2
  have hβ : 1/2 ≤ β := by dsimp [β]; linarith
  have hβ1 : β ≤ 1 := by
    dsimp [β]
    exact sub_le_self _ (div_nonneg hA.1.le (by positivity))
  have hβσ : β ≤ σ := hβ1.trans hσ.le
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hZ : 0 ≤ CZ*P := mul_nonneg hCZ.le hP
  obtain ⟨ha,hb⟩ := hstrip T hT
  have hsub : Icc β σ ×ℂ Icc (-T) T ⊆ inverseZetaRectangle A T := by
    intro s hs
    obtain ⟨hsr,hsi⟩ := mem_reProdIm.mp hs
    exact mem_reProdIm.mpr ⟨⟨hsr.1,hsr.2.trans hσ2⟩,hsi⟩
  have hhol : HolomorphicOn regularizedInverseZeta (Icc β σ ×ℂ Icc (-T) T) :=
    ha.differentiableOn.mono hsub
  have hbound : ∀ s ∈ Icc β σ ×ℂ Icc (-T) T,
      ‖regularizedInverseZeta s‖ ≤ CZ*P := fun s hs => hb s (hsub hs)
  let f := moebiusSmoothedPerronIntegrand ν ε X
  have hi : Integrable (fun t : ℝ => f (σ+t*I)) :=
    moebiusSmoothedPerronIntegrand_integrable hν hpos hsupp hmass
      (by linarith) hε hε1 hσ hσ2
  have hright := hR hε hε1 (by linarith : 0 < X) hσ hσ2
  have htail1 := norm_perron_tail_lower (f := f)
    (by linarith : σ ≠ 0) (by linarith : 3 < T)
    (show 0 ≤ B1*‖riemannZeta (σ : ℂ)‖*X^σ/ε by positivity) hi hright
  have htail2 := norm_perron_tail_upper (f := f)
    (by linarith : σ ≠ 0) (by linarith : 3 < T)
    (show 0 ≤ B1*‖riemannZeta (σ : ℂ)‖*X^σ/ε by positivity) hi hright
  have hz0 : ‖riemannZeta (σ : ℂ)‖ ≤ CZ0*Real.log X := by
    convert hZ0 σ ⟨hσ,hσ2⟩ using 1
    dsimp [σ]
    simp
  have hXpow : X^σ = Real.exp 1*X := mertens_rightContour_rpow (by linarith)
  have houter : (B1*‖riemannZeta (σ : ℂ)‖*X^σ/ε)/T ≤
      (K1/2)*(X*Real.log X/(ε*T)) := by
    calc
      _ ≤ (B1*(CZ0*Real.log X)*X^σ/ε)/T := by gcongr
      _ = _ := by rw [hXpow]; dsimp [K1]; ring
  have hbottom := hH hε hε1 (by linarith : 1 ≤ X) (by linarith : 0 < β)
    hβσ hσ2 (by linarith : 0 < T) hZ hbound (-T) (by simp)
  have htop := hH hε hε1 (by linarith : 1 ≤ X) (by linarith : 0 < β)
    hβσ hσ2 (by linarith : 0 < T) hZ hbound T (by simp)
  have hhoriz : 2*B2*(CZ*P)*X^σ/(ε*T^2) =
      (K2/2)*(X*P/(ε*T^2)) := by rw [hXpow]; dsimp [K2]; ring
  rw [hhoriz] at hbottom htop
  have hleft := hL hε hε1 (by linarith : 0 < X) hβ hβσ hσ2
    (by linarith : 0 ≤ T) hZ hbound
  have hleft' : 8*B3*(CZ*P)*X^β*T/ε = K3*(X^β*T*P/ε) := by
    dsimp [K3]
    ring
  rw [hleft'] at hleft
  have heq := moebiusSmoothedPerron_shift_rectangle hν hpos hsupp hmass
    (by linarith : 0 < X) hε hε1 (by linarith : 0 < β) hβσ hσ hσ2
    (by linarith : 0 ≤ T) hhol
  have htotal : ‖moebiusSmoothedSum ν ε X‖ ≤
      K1*(X*Real.log X/(ε*T)) + K2*(X*P/(ε*T^2)) + K3*(X^β*T*P/ε) := by
    rw [heq]
    calc
      _ ≤ ‖((1 : ℂ)/(2*(Real.pi : ℂ)*I))*(I*∫t in Iic (-T), f (σ+t*I))‖ +
        ‖HIntegral' f β σ (-T)‖ +
        ‖((1 : ℂ)/(2*(Real.pi : ℂ)*I))*VIntegral f β (-T) T‖ +
        ‖HIntegral' f β σ T‖ +
        ‖((1 : ℂ)/(2*(Real.pi : ℂ)*I))*(I*∫t in Ici T, f (σ+t*I))‖ := by
          exact norm_five_contour_pieces _ _ _ _ _
      _ ≤ (K1/2)*(X*Real.log X/(ε*T)) + (K2/2)*(X*P/(ε*T^2)) +
          K3*(X^β*T*P/ε) + (K2/2)*(X*P/(ε*T^2)) + (K1/2)*(X*Real.log X/(ε*T)) := by
          exact add_le_add (add_le_add (add_le_add (add_le_add
            (htail1.trans houter) hbottom) hleft) htop) (htail2.trans houter)
      _ = _ := by ring
  have hu : 0 ≤ X*Real.log X/(ε*T) := by positivity
  have hv : 0 ≤ X*P/(ε*T^2) := by positivity
  have hw : 0 ≤ X^β*T*P/ε := by positivity
  change ‖moebiusSmoothedSum ν ε X‖ ≤ (K1+K2+K3)*
    (X*Real.log X/(ε*T)+X*P/(ε*T^2)+X^β*T*P/ε)
  apply htotal.trans
  have h1 := mul_le_mul_of_nonneg_right (show K1 ≤ K1+K2+K3 by linarith) hu
  have h2 := mul_le_mul_of_nonneg_right (show K2 ≤ K1+K2+K3 by linarith) hv
  have h3 := mul_le_mul_of_nonneg_right (show K3 ≤ K1+K2+K3 by linarith) hw
  nlinarith

end GoldbachChowla
