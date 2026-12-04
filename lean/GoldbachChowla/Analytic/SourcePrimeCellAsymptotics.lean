import GoldbachChowla.Analytic.SourcePrimeCellMass

/-! Unconditional upper bounds for the actual positive loss in one fixed
certificate cell with a fixed lower-endpoint padding.  The remaining-prime
input is the proved theta PNT at the actual scale.  The free prime axes
have the proved first-Mertens box-volume limit.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Topology

namespace GoldbachChowla

open Filter Finset Real

theorem sourceShellLog_left_pos_eventually (s : Shell) :
    ∀ᶠ N : ℕ in atTop, 0 < Real.log (s.left*N) := by
  have hh : Tendsto (fun N : ℕ => s.left*(N : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop s.left_pos tendsto_natCast_atTop_atTop
  exact (Real.tendsto_log_atTop.comp hh).eventually_gt_atTop 0

theorem sourceShellLogRatio_tendsto (s : Shell) :
    Tendsto (fun N : ℕ => Real.log N/Real.log (s.left*N)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun N : ℕ => Real.log s.left/Real.log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hi : Tendsto (fun N : ℕ => (1+Real.log s.left/Real.log N)⁻¹) atTop (𝓝 1) := by
    convert (tendsto_const_nhds.add hc).inv₀ (by norm_num : (1 : ℝ)+0 ≠ 0) using 1 <;>
      norm_num
  apply hi.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hLn : Real.log (N : ℝ) ≠ 0 := (Real.log_pos hN1).ne'
  rw [Real.log_mul s.left_pos.ne' hNp.ne', one_add_div hLn, inv_div]
  congr 1
  ring

theorem sourceCellHeight_padded_volume (m r : ℕ) (hm : 0 < m) (t : List ℕ) (δ : ℝ) :
    sourceCellHeight m r t*(1/(m : ℝ)+δ)^r =
      (Certificate.cellCharge m t : ℝ)/Certificate.scale*(1+(m : ℝ)*δ)^r := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have heq : (m : ℝ)*(1/(m : ℝ)+δ) = 1+(m : ℝ)*δ := by
    field_simp [hm0]
  calc
    _ = ((Certificate.cellCharge m t : ℝ)/Certificate.scale)*
        ((m : ℝ)^r*(1/(m : ℝ)+δ)^r) := by unfold sourceCellHeight; ring
    _ = ((Certificate.cellCharge m t : ℝ)/Certificate.scale)*
        ((m : ℝ)*(1/(m : ℝ)+δ))^r := by rw [mul_pow]
    _ = _ := by rw [heq]

theorem sourceCell_weighted_box_tendsto (m r : ℕ) (hm : 0 < m) (t : List ℕ)
    (δ : ℝ) (hδ : 0 < δ) (ha : ∀ i, 0 < sourceCellLower m r t δ i) :
    Tendsto (fun N : ℕ => PrimeHarmonic.primeLogHarmonicBoxSum N
      (sourceCellLower m r t δ) (sourceCellUpper m r t)) atTop
      (𝓝 ((1/(m : ℝ)+δ)^r)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hwidth : ∀ i : Fin r, sourceCellUpper m r t i-sourceCellLower m r t δ i =
      1/(m : ℝ)+δ := by intro i; unfold sourceCellUpper sourceCellLower; ring
  have hab : ∀ i : Fin r, sourceCellLower m r t δ i < sourceCellUpper m r t i := by
    intro i
    have hp : 0 < sourceCellUpper m r t i-sourceCellLower m r t δ i := by
      rw [hwidth i]
      positivity
    linarith
  have hh := PrimeHarmonic.primeLogHarmonicBoxSum_nat_tendsto ha hab
  simp_rw [hwidth] at hh
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hh

/-- Actual positive tuple loss on one fixed padded prime box is bounded by
the actual integer certificate cell charge, with the explicit padding
inflation and any prescribed positive error. No PNT or mass hypothesis
remains an input. The finite upper-coordinate exponent condition keeps
the actual final prime axis in a fixed power range. -/
theorem sourcePrimeCellBoxMass_eventually_le
    (s : Shell) (m r : ℕ) (t : List ℕ) (δ : ℝ)
    (hm : 8 ≤ m) (ht : t.length = r) (hbudget : t.sum+t.getLastD 0 < m)
    (hδ : 0 < δ) (ha : ∀ i, 0 < sourceCellLower m r t δ i)
    (hb : (∑ i, sourceCellUpper m r t i) ≤ (15/16 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, sourcePrimeCellBoxMass s N m r t δ ≤
      ((Certificate.cellCharge m t : ℝ)/Certificate.scale*(1+(m : ℝ)*δ)^r+ε)*
        shellLength s N := by
  let Q := sourceCellHeight m r t
  let A := (Certificate.cellCharge m t : ℝ)/Certificate.scale*(1+(m : ℝ)*δ)^r
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAeq : A = Q*(1/(m : ℝ)+δ)^r :=
    (sourceCellHeight_padded_volume m r (by omega) t δ).symm
  have hF : Tendsto (fun N : ℕ => Q*(Real.log N/Real.log (s.left*N))^r*
      PrimeHarmonic.primeLogHarmonicBoxSum N (sourceCellLower m r t δ)
        (sourceCellUpper m r t)) atTop (𝓝 A) := by
    rw [hAeq]
    simpa only [one_pow, mul_one] using
      (tendsto_const_nhds.mul ((sourceShellLogRatio_tendsto s).pow r)).mul
        (sourceCell_weighted_box_tendsto m r (by omega) t δ hδ ha)
  let η := ε/(2*(A+1))
  have hAp : 0 < A+1 := by linarith
  have hη : 0 < η := by dsimp [η]; positivity
  have hηeq : η*(A+1) = ε/2 := by
    dsimp [η]
    field_simp [hAp.ne']
  have hmargin : (1+η)*A < A+ε := by nlinarith only [hηeq, hη, hε]
  have hscalar := (hF.const_mul (1+η)).eventually (gt_mem_nhds hmargin)
  filter_upwards [hscalar, sourceShellLog_left_pos_eventually s,
    primeThetaShellMass_uniform_relative s (1/16) (by norm_num) hη,
    eventually_ge_atTop (2 : ℕ)] with N hscalarN hL htheta hN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hNpos : 0 < N := by omega
  have htheta' : ∀ M : ℕ, 0 < M → (M : ℝ) ≤ (N : ℝ)^(15/16 : ℝ) →
      primeThetaShellMass s N M ≤ (1+η)*(shellLength s N/M) := by
    intro M hM hMpwr
    have hMpwr' : (M : ℝ) ≤ (N : ℝ)^(1-(1/16 : ℝ)) := by
      norm_num only [show (1 : ℝ)-1/16 = 15/16 by norm_num]
      exact hMpwr
    have hh := (le_abs_self (primeThetaShellMass s N M-shellLength s N/M)).trans
      (htheta M hM hMpwr')
    nlinarith only [hh]
  have hfinite := sourcePrimeCellBoxMass_le_theta_box s N m r t δ η hm ht hbudget
    hN1 hL hb htheta'
  have hlen : 0 ≤ shellLength s N := (shellLength_pos s hNpos).le
  calc
    _ ≤ (1+η)*shellLength s N*
        (Q*(Real.log N/Real.log (s.left*N))^r*
          PrimeHarmonic.primeLogHarmonicBoxSum N (sourceCellLower m r t δ)
            (sourceCellUpper m r t)) := hfinite
    _ = ((1+η)*(Q*(Real.log N/Real.log (s.left*N))^r*
          PrimeHarmonic.primeLogHarmonicBoxSum N (sourceCellLower m r t δ)
            (sourceCellUpper m r t)))*shellLength s N := by ring
    _ ≤ (A+ε)*shellLength s N := mul_le_mul_of_nonneg_right hscalarN.le hlen

end GoldbachChowla
