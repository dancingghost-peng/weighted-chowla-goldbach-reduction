import GoldbachChowla.Analytic.GYConvolutionBounds
import GoldbachChowla.Analytic.GYBaselineBounds
import GoldbachChowla.Analytic.GYUniformOptimization

/-! Uniform actual GY cancellation on every fixed positive power range.
The kernel, its total, both absolute moments, and both Moebius baselines
are proved dependencies rather than hypotheses of the final theorem. -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped BigOperators

namespace GoldbachChowla

theorem gyUniform_log_precision_nonneg (ρ P : ℝ) (hρ : 0 < ρ) (hP : 0 ≤ P) :
    ∃ C > 0, ∀ᶠ N : ℕ in atTop, ∀ x : ℝ,
      (N : ℝ)^ρ ≤ x → x ≤ (N : ℝ) → Even N →
        |gyMassPartialReal x N| ≤ C/(Real.log N)^P ∧
        |gyLogPartialReal x N-singularSeries N| ≤ C/(Real.log N)^P := by
  obtain ⟨K0,hK0,hL1⟩ := gyKernel_l1_log_bound
  obtain ⟨K1,hK1,hMoment⟩ := gyKernel_quarter_moment_bound (by positivity : 0 < ρ/16)
  obtain ⟨A,hA,hbase⟩ := gyMuBaselines_log_precision (P+2)
  obtain ⟨Y0,hY0⟩ := eventually_atTop.mp hbase
  let H : ℝ := 4*K0*A/(ρ/2)^(P+2)
  have hH : 0 < H := by dsimp [H]; positivity
  have hDinf : Tendsto (fun N : ℕ => (N : ℝ)^(ρ/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < ρ/2)).comp tendsto_natCast_atTop_atTop
  have hTailEvent := (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop).eventually
    (gy_polylog_power_tail (ρ/16) (by positivity) P)
  have hLogEvent := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 : ℝ)
  refine ⟨H+3*K1,by positivity,?_⟩
  filter_upwards [hDinf.eventually_ge_atTop Y0,hTailEvent,hLogEvent,eventually_ge_atTop (3 : ℕ)]
    with N hDlarge hTail hLog hN3
  change 1 ≤ Real.log (N : ℝ) at hLog
  intro x hxlow hxup heven
  have hN : N ≠ 0 := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hLogPos : 0 < Real.log (N : ℝ) := by linarith
  have hTailN : (1+Real.log (N : ℝ))^2*(N : ℝ)^(-ρ/16) ≤ 1/(Real.log N)^P := by
    simpa only [neg_div] using hTail
  let D : ℝ := (N : ℝ)^(ρ/2)
  let E : ℝ := A/((ρ/2)*Real.log N)^(P+2)
  let B : ℝ := 2*(1+Real.log N)^2
  let L : ℝ := ∑' d : ℕ, |gyConvolutionKernel N d|
  let M : ℝ := ∑' d : ℕ, gyKernelMoment N (1/4) d
  have hDpos : 0 < D := Real.rpow_pos_of_pos hNpos _
  have hD1 : 1 ≤ D := Real.one_le_rpow hN1 (by positivity)
  have hDx : D ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : ρ/2 ≤ ρ)).trans hxlow
  have hxpos : 0 < x := hDpos.trans_le hDx
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hL : L ≤ K0*(1+Real.log N)^2 := (hL1 N hN).2
  have hM : M ≤ K1*(N : ℝ)^(ρ/16) := (hMoment N hN).2
  have hMn : 0 ≤ M := tsum_nonneg (fun d => gyKernelMoment_nonneg N d (1/4))
  have hhead : ∀ d ∈ Finset.Icc 1 ⌊x⌋₊, (d : ℝ) ≤ D →
      |gyMuMassBaselineReal (x/(d : ℝ))| ≤ E ∧
      |gyMuLogBaselineReal (x/(d : ℝ))-1| ≤ E := by
    intro d hd hdD
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    have hDY : D ≤ x/(d : ℝ) := by
      apply (le_div_iff₀ hdpos).mpr
      calc
        D*(d : ℝ) ≤ D*D := mul_le_mul_of_nonneg_left hdD hDpos.le
        _ = (N : ℝ)^ρ := by dsimp [D]; simpa only [pow_two] using gy_split_square (ρ := ρ) hNpos.le
        _ ≤ x := hxlow
    have hb := hY0 (x/(d : ℝ)) (hDlarge.trans hDY)
    have hlog : (ρ/2)*Real.log (N : ℝ) ≤ Real.log (x/(d : ℝ)) := by
      have hh := Real.log_le_log hDpos hDY
      dsimp [D] at hh
      rwa [Real.log_rpow hNpos] at hh
    have hdenpos : 0 < ((ρ/2)*Real.log (N : ℝ))^(P+2) := by positivity
    have hpows : ((ρ/2)*Real.log (N : ℝ))^(P+2) ≤ (Real.log (x/(d : ℝ)))^(P+2) :=
      Real.rpow_le_rpow (by positivity) hlog (by linarith)
    have htransfer : A/(Real.log (x/(d : ℝ)))^(P+2) ≤ E :=
      div_le_div_of_nonneg_left hA.le hdenpos hpows
    exact ⟨hb.1.trans htransfer,hb.2.trans htransfer⟩
  have hall : ∀ d ∈ Finset.Icc 1 ⌊x⌋₊,
      |gyMuMassBaselineReal (x/(d : ℝ))| ≤ B ∧
      |gyMuLogBaselineReal (x/(d : ℝ))-1| ≤ B := by
    intro d hd
    have hd' := Finset.mem_Icc.mp hd
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd'.1
    have hdpos : (0 : ℝ) < d := by linarith
    have hdx : (d : ℝ) ≤ x := (Nat.cast_le.mpr hd'.2).trans (Nat.floor_le hxpos.le)
    have hY1 : 1 ≤ x/(d : ℝ) := (one_le_div hdpos).mpr hdx
    have hYN : x/(d : ℝ) ≤ (N : ℝ) := (div_le_self hxpos.le hd1).trans hxup
    exact gyMuBaselines_trivial_bound hY1 hYN
  have hMass := gyMassPartialReal_error_of_baseline_bounds N hN hxpos hDpos hE hB
    (fun d hd hdD => (hhead d hd hdD).1) (fun d hd => (hall d hd).1)
  have hWeighted := gyLogPartialReal_error_of_baseline_bounds N hN heven hxpos hDpos hE hB
    (fun d hd hdD => (hhead d hd hdD).2) (fun d hd => (hall d hd).2)
  have hHeadBound : E*L ≤ H/(Real.log N)^P := by
    calc
      _ ≤ E*(K0*(1+Real.log N)^2) := mul_le_mul_of_nonneg_left hL hE
      _ ≤ E*(K0*(4*(Real.log N)^2)) := by
        gcongr
        nlinarith only [hLog,sq_nonneg (Real.log (N : ℝ)-1)]
      _ = K0*((A/((ρ/2)*Real.log N)^(P+2))*(4*(Real.log N)^2)) := by dsimp [E]; ring
      _ = K0*((4*A/(ρ/2)^(P+2))/(Real.log N)^P) := by
        rw [gy_head_log_identity hLogPos hρ]
      _ = _ := by dsimp [H]; ring
  have hxpow : x^(-(1 : ℝ)/4) ≤ D^(-(1 : ℝ)/4) :=
    Real.rpow_le_rpow_of_nonpos hDpos hDx (by norm_num)
  have hB1 : B+1 ≤ 3*(1+Real.log N)^2 := by
    dsimp [B]
    nlinarith only [hLog,sq_nonneg (Real.log (N : ℝ))]
  have hTailBound : B*D^(-(1 : ℝ)/4)*M+x^(-(1 : ℝ)/4)*M ≤ (3*K1)/(Real.log N)^P := by
    calc
      _ ≤ B*D^(-(1 : ℝ)/4)*M+D^(-(1 : ℝ)/4)*M :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hxpow hMn)
      _ = (B+1)*D^(-(1 : ℝ)/4)*M := by ring
      _ ≤ (3*(1+Real.log N)^2)*D^(-(1 : ℝ)/4)*(K1*(N : ℝ)^(ρ/16)) := by
        gcongr
      _ = 3*K1*((1+Real.log N)^2*(N : ℝ)^(-ρ/16)) := by
        rw [show (3*(1+Real.log N)^2)*D^(-(1 : ℝ)/4)*(K1*(N : ℝ)^(ρ/16)) =
          3*K1*((1+Real.log N)^2*(D^(-(1 : ℝ)/4)*(N : ℝ)^(ρ/16))) by ring]
        dsimp [D]
        rw [gy_split_quarter_power hNpos]
      _ ≤ 3*K1*(1/(Real.log N)^P) := mul_le_mul_of_nonneg_left hTailN (by positivity)
      _ = _ := by ring
  have hExtra : 0 ≤ x^(-(1 : ℝ)/4)*M := mul_nonneg (Real.rpow_nonneg hxpos.le _) hMn
  change |gyMassPartialReal x N| ≤ _ ∧ |gyLogPartialReal x N-singularSeries N| ≤ _
  have hMass' : |gyMassPartialReal x N| ≤ E*L+B*D^(-(1 : ℝ)/4)*M+x^(-(1 : ℝ)/4)*M :=
    hMass.trans (le_add_of_nonneg_right hExtra)
  have hFinal : E*L+B*D^(-(1 : ℝ)/4)*M+x^(-(1 : ℝ)/4)*M ≤ (H+3*K1)/(Real.log N)^P := by
    calc
      _ = E*L+(B*D^(-(1 : ℝ)/4)*M+x^(-(1 : ℝ)/4)*M) := by ring
      _ ≤ H/(Real.log N)^P+(3*K1)/(Real.log N)^P := add_le_add hHeadBound hTailBound
      _ = _ := by ring
  exact ⟨hMass'.trans hFinal,hWeighted.trans hFinal⟩

theorem gyUniform_log_precision (ρ P : ℝ) (hρ : 0 < ρ) :
    ∃ C > 0, ∀ᶠ N : ℕ in atTop, ∀ x : ℝ,
      (N : ℝ)^ρ ≤ x → x ≤ (N : ℝ) → Even N →
        |gyMassPartialReal x N| ≤ C/(Real.log N)^P ∧
        |gyLogPartialReal x N-singularSeries N| ≤ C/(Real.log N)^P := by
  obtain ⟨C,hC,hbound⟩ := gyUniform_log_precision_nonneg ρ (max P 0) hρ (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 : ℝ)]
    with N hb hlog
  change 1 ≤ Real.log (N : ℝ) at hlog
  intro x hxlow hxup heven
  have hpow : (Real.log (N : ℝ))^P ≤ (Real.log (N : ℝ))^(max P 0) :=
    Real.rpow_le_rpow_of_exponent_le hlog (le_max_left _ _)
  have htransfer : C/(Real.log (N : ℝ))^(max P 0) ≤ C/(Real.log (N : ℝ))^P :=
    div_le_div_of_nonneg_left hC.le (by positivity) hpow
  exact ⟨(hb x hxlow hxup heven).1.trans htransfer,(hb x hxlow hxup heven).2.trans htransfer⟩

theorem gyUniform_nat_log_precision (ρ P : ℝ) (hρ : 0 < ρ) :
    ∃ C > 0, ∀ᶠ N : ℕ in atTop, ∀ x : ℕ,
      (N : ℝ)^ρ ≤ (x : ℝ) → x ≤ N → Even N →
        |gyMassPartial x N| ≤ C/(Real.log N)^P ∧
        |gyLogPartial x N-singularSeries N| ≤ C/(Real.log N)^P := by
  obtain ⟨C,hC,hbound⟩ := gyUniform_log_precision ρ P hρ
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with N hb
  intro x hxlow hxup heven
  simpa only [gyMassPartialReal_natCast,gyLogPartialReal_natCast] using
    hb (x : ℝ) hxlow (Nat.cast_le.mpr hxup) heven

end GoldbachChowla
