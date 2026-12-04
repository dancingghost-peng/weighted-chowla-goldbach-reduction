import Fractional.PrimeQuadratureLimit

/-! A fixed lower endpoint below 8/25, followed by its continuous endpoint limit.
This separates the fixed-box Mertens limit from the later arithmetic support
comparison. No variable-mesh or uniform sieve estimate is asserted. -/
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open MeasureTheory Filter
open scoped Interval BigOperators Topology Classical

namespace GoldbachChowla.PublicSupplement.Fractional

def continuousTightKernelFrom (a : ℝ) (z : ℝ×ℝ) : ℝ :=
  16*clippedWeightedKernel tightLamR tightDenR a tightLamR a tightLamR z.1 z.2

theorem continuous_continuousTightKernelFrom {a : ℝ} (ha : 0<a) (hab : a<tightLamR) :
    Continuous (continuousTightKernelFrom a) := by
  have hc := continuous_clippedWeightedKernel (lam := tightLamR) (d := tightDenR)
    (u := a) (v := tightLamR) (r := a) (s := tightLamR)
    ha ha hab.le hab.le (by norm_num [tightLamR,tightCutoffQ])
  exact continuous_const.mul hc

theorem continuousTightKernelFrom_eq {a x y : ℝ}
    (hx : x∈Set.Icc a tightLamR) (hy : y∈Set.Icc a tightLamR) :
    continuousTightKernelFrom a (x,y)=actualTightKernel (x,y) := by
  unfold continuousTightKernelFrom actualTightKernel
  rw [clippedWeightedKernel_eq hx hy]
  unfold weightedKernel
  rw [actualAffine_eq_hinge hx.2,actualAffine_eq_hinge hy.2]

theorem continuousTightKernelFrom_nonneg {a x y : ℝ} (ha : 0<a)
    (hx : x∈Set.Icc a tightLamR) (hy : y∈Set.Icc a tightLamR) :
    0≤continuousTightKernelFrom a (x,y) := by
  rw [continuousTightKernelFrom_eq hx hy]
  have hx0 : 0<x := ha.trans_le hx.1
  have hy0 : 0<y := ha.trans_le hy.1
  have hk : 0≤kernel x y := by unfold kernel; positivity
  have hcutoff : (1 : ℝ)/3<tightLamR := by norm_num [tightLamR,tightCutoffQ]
  exact mul_nonneg (by norm_num) (mul_nonneg
    (mul_nonneg (hingeWeight_nonneg hcutoff) (hingeWeight_nonneg hcutoff)) hk)

def hingeKernelSquareIntegral (a : ℝ) : ℝ :=
  ∫ x in a..tightLamR, ∫ y in a..tightLamR, actualTightKernel (x,y)

theorem continuousTightKernelFrom_double_integral {a : ℝ} (hab : a≤tightLamR) :
    (∫ x in a..tightLamR, ∫ y in a..tightLamR,
      continuousTightKernelFrom a (x,y))=hingeKernelSquareIntegral a := by
  unfold hingeKernelSquareIntegral
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le hab] at hx
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le hab] at hy
  exact continuousTightKernelFrom_eq hx hy

def primeWeightedKernelSumFrom (a : ℝ) (N : ℕ) : ℝ :=
  continuousPrimeLogSum actualTightKernel a tightLamR N

theorem continuousPrimeLogSumFrom_eq {a : ℝ} {N : ℕ} (hN : (1 : ℝ)<N) :
    continuousPrimeLogSum (continuousTightKernelFrom a) a tightLamR N=
      primeWeightedKernelSumFrom a N := by
  unfold primeWeightedKernelSumFrom continuousPrimeLogSum
  apply Finset.sum_congr rfl
  intro p hp
  have h := (GoldbachChowla.PrimeHarmonic.mem_primeHarmonicBox_iff hN).1 hp
  have hx : (primeLogPoint N p).1∈Set.Icc a tightLamR :=
    ⟨(h 0).2.1.le,(h 0).2.2⟩
  have hy : (primeLogPoint N p).2∈Set.Icc a tightLamR :=
    ⟨(h 1).2.1.le,(h 1).2.2⟩
  rw [show continuousTightKernelFrom a (primeLogPoint N p)=actualTightKernel (primeLogPoint N p)
    from continuousTightKernelFrom_eq hx hy]

theorem primeWeightedKernelSumFrom_eventually_le {a ε : ℝ}
    (ha : 0<a) (hab : a<tightLamR) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, primeWeightedKernelSumFrom a N≤hingeKernelSquareIntegral a+ε := by
  have h := continuousPrimeLogSum_eventually_le (continuousTightKernelFrom a)
    (continuous_continuousTightKernelFrom ha hab) ha hab
    (fun x hx y hy => continuousTightKernelFrom_nonneg ha hx hy) hε
  filter_upwards [h,eventually_ge_atTop (2 : ℕ)] with N hN hN2
  have hN1 : (1 : ℝ)<N := by exact_mod_cast hN2
  rwa [continuousPrimeLogSumFrom_eq hN1,
    continuousTightKernelFrom_double_integral hab.le] at hN

theorem hingeKernelSquareIntegral_alpha :
    hingeKernelSquareIntegral ((8 : ℝ)/25)=globalHingeIntegral := by
  unfold hingeKernelSquareIntegral actualTightKernel globalHingeIntegral
  simp only [intervalIntegral.integral_const_mul]

/-- Global continuity of lower-square integrals for globally continuous F.
Both changing lower endpoints are handled by reversing the primitive. -/
theorem continuous_lower_square_integral (F : ℝ×ℝ→ℝ) (hF : Continuous F) (b : ℝ) :
    Continuous (fun a : ℝ => ∫ x in a..b, ∫ y in a..b, F (x,y)) := by
  have hinner : Continuous (fun z : ℝ×ℝ => ∫ y in z.1..b, F (z.2,y)) := by
    have hfc : Continuous (Function.uncurry (fun z : ℝ×ℝ => fun y : ℝ => F (z.2,y))) :=
      hF.comp (continuous_fst.snd.prodMk continuous_snd)
    have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := b) hfc continuous_fst
    convert h.neg using 1
    funext z
    exact intervalIntegral.integral_symm (μ := volume) (f := fun y => F (z.2,y)) b z.1
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := b) (f := fun a x => ∫ y in a..b, F (x,y)) hinner continuous_id
  convert h.neg using 1
  funext a
  exact intervalIntegral.integral_symm (μ := volume)
    (f := fun x => ∫ y in a..b, F (x,y)) b a

theorem hingeKernelSquareIntegral_eq_clipped {a : ℝ}
    (ha : (1 : ℝ)/4≤a) (hab : a≤tightLamR) :
    hingeKernelSquareIntegral a=
      ∫ x in a..tightLamR, ∫ y in a..tightLamR, continuousTightKernelFrom ((1 : ℝ)/4) (x,y) := by
  unfold hingeKernelSquareIntegral
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le hab] at hx
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le hab] at hy
  exact (continuousTightKernelFrom_eq ⟨ha.trans hx.1,hx.2⟩ ⟨ha.trans hy.1,hy.2⟩).symm

theorem hingeKernelSquareIntegral_tendsto_alpha :
    Tendsto hingeKernelSquareIntegral (𝓝 ((8 : ℝ)/25)) (𝓝 globalHingeIntegral) := by
  have hc := continuous_lower_square_integral (continuousTightKernelFrom ((1 : ℝ)/4))
    (continuous_continuousTightKernelFrom (by norm_num)
      (by norm_num [tightLamR,tightCutoffQ])) tightLamR
  have hat :
      (∫ x in (8 : ℝ)/25..tightLamR, ∫ y in (8 : ℝ)/25..tightLamR,
        continuousTightKernelFrom ((1 : ℝ)/4) (x,y))=globalHingeIntegral := by
    rw [← hingeKernelSquareIntegral_eq_clipped (by norm_num)
      (by norm_num [tightLamR,tightCutoffQ]),hingeKernelSquareIntegral_alpha]
  have ht := hc.continuousAt (x := (8 : ℝ)/25)
  rw [ContinuousAt,hat] at ht
  have heq : ∀ᶠ a : ℝ in 𝓝 ((8 : ℝ)/25),
      hingeKernelSquareIntegral a=
        ∫ x in a..tightLamR, ∫ y in a..tightLamR, continuousTightKernelFrom ((1 : ℝ)/4) (x,y) := by
    filter_upwards [Ioo_mem_nhds (show (1 : ℝ)/4<(8 : ℝ)/25 by norm_num)
      (show (8 : ℝ)/25<tightLamR by norm_num [tightLamR,tightCutoffQ])] with a ha
    exact hingeKernelSquareIntegral_eq_clipped ha.1.le ha.2.le
  exact ht.congr' (heq.mono fun a ha => ha.symm)

theorem exists_lower_endpoint_integral_lt_above {a₀ ε : ℝ}
    (ha₀ : a₀<(8 : ℝ)/25) (hε : 0<ε) :
    ∃ a : ℝ, a₀<a ∧ a<(8 : ℝ)/25 ∧
      hingeKernelSquareIntegral a<globalHingeIntegral+ε := by
  have hbound := hingeKernelSquareIntegral_tendsto_alpha.eventually
    (gt_mem_nhds (lt_add_of_pos_right globalHingeIntegral hε))
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hbound
  let d : ℝ := min δ ((8 : ℝ)/25-a₀)
  have hd0 : 0<d := lt_min hδ (sub_pos.mpr ha₀)
  have hdδ : d≤δ := min_le_left _ _
  have hdα : d≤(8 : ℝ)/25-a₀ := min_le_right _ _
  refine ⟨(8 : ℝ)/25-d/2,by linarith,by linarith,?_⟩
  apply hsub
  rw [Metric.mem_ball,Real.dist_eq,sub_sub_cancel_left,abs_neg,
    abs_of_pos (half_pos hd0)]
  linarith

theorem exists_lower_endpoint_integral_lt {ε : ℝ} (hε : 0<ε) :
    ∃ a : ℝ, 0<a ∧ a<(8 : ℝ)/25 ∧
      hingeKernelSquareIntegral a<globalHingeIntegral+ε :=
  exists_lower_endpoint_integral_lt_above (by norm_num) hε

theorem primeWeightedKernelSumFrom_near_alpha_eventually_le_above {a₀ ε : ℝ}
    (ha₀ : 0≤a₀) (ha₀α : a₀<(8 : ℝ)/25) (hε : 0<ε) :
    ∃ a : ℝ, a₀<a ∧ a<(8 : ℝ)/25 ∧
      ∀ᶠ N : ℕ in atTop, primeWeightedKernelSumFrom a N≤globalHingeIntegral+ε := by
  obtain ⟨a,ha,haα,hI⟩ := exists_lower_endpoint_integral_lt_above ha₀α (half_pos hε)
  have hab : a<tightLamR := haα.trans (by norm_num [tightLamR,tightCutoffQ])
  refine ⟨a,ha,haα,?_⟩
  filter_upwards [primeWeightedKernelSumFrom_eventually_le (ha₀.trans_lt ha) hab
    (half_pos hε)] with N hN
  linarith

/-- The quantifier order needed by arithmetic support comparison: choose a
fixed lower endpoint below alpha, then take N sufficiently large. -/
theorem primeWeightedKernelSumFrom_near_alpha_eventually_le {ε : ℝ} (hε : 0<ε) :
    ∃ a : ℝ, 0<a ∧ a<(8 : ℝ)/25 ∧
      ∀ᶠ N : ℕ in atTop, primeWeightedKernelSumFrom a N≤globalHingeIntegral+ε := by
  obtain ⟨a,ha,haα,hI⟩ := exists_lower_endpoint_integral_lt (half_pos hε)
  have hab : a<tightLamR := haα.trans (by norm_num [tightLamR,tightCutoffQ])
  refine ⟨a,ha,haα,?_⟩
  filter_upwards [primeWeightedKernelSumFrom_eventually_le ha hab (half_pos hε)] with N hN
  linarith

theorem exists_lower_endpoint_primeSum_lt_displayed :
    ∃ a : ℝ, 0<a ∧ a<(8 : ℝ)/25 ∧
      ∀ᶠ N : ℕ in atTop, primeWeightedKernelSumFrom a N<(998957933 : ℝ)/10^10 := by
  have hgap : 0<(998957933 : ℝ)/10^10-globalHingeIntegral :=
    sub_pos.mpr globalHingeIntegral_lt_displayed
  obtain ⟨a,ha,haα,h⟩ := primeWeightedKernelSumFrom_near_alpha_eventually_le (half_pos hgap)
  refine ⟨a,ha,haα,?_⟩
  filter_upwards [h] with N hN
  linarith

theorem exists_lower_endpoint_primeSum_lt_displayed_above :
    ∃ a : ℝ, (3 : ℝ)/10<a ∧ a<(8 : ℝ)/25 ∧
      ∀ᶠ N : ℕ in atTop, primeWeightedKernelSumFrom a N<(998957933 : ℝ)/10^10 := by
  have hgap : 0<(998957933 : ℝ)/10^10-globalHingeIntegral :=
    sub_pos.mpr globalHingeIntegral_lt_displayed
  obtain ⟨a,ha,haα,h⟩ := primeWeightedKernelSumFrom_near_alpha_eventually_le_above
    (a₀ := (3 : ℝ)/10) (by norm_num) (by norm_num) (half_pos hgap)
  refine ⟨a,ha,haα,?_⟩
  filter_upwards [h] with N hN
  linarith

def certifiedPrimeBudget : ℝ :=
  (((998957932722265 : ℝ)/10^16)+((998957933 : ℝ)/10^10))/2

theorem certifiedPrimeBudget_nonneg : 0≤certifiedPrimeBudget := by
  norm_num [certifiedPrimeBudget]

theorem certifiedPrimeBudget_lt_displayed :
    certifiedPrimeBudget<(998957933 : ℝ)/10^10 := by
  norm_num [certifiedPrimeBudget]

theorem exists_lower_endpoint_primeSum_le_budget :
    ∃ a : ℝ, (3 : ℝ)/10<a ∧ a<(8 : ℝ)/25 ∧
      ∀ᶠ N : ℕ in atTop, primeWeightedKernelSumFrom a N≤certifiedPrimeBudget := by
  have hgap : 0<((998957933 : ℝ)/10^10-(998957932722265 : ℝ)/10^16)/2 := by norm_num
  obtain ⟨a,ha,haα,h⟩ := primeWeightedKernelSumFrom_near_alpha_eventually_le_above
    (a₀ := (3 : ℝ)/10) (by norm_num) (by norm_num) hgap
  refine ⟨a,ha,haα,?_⟩
  filter_upwards [h] with N hN
  unfold certifiedPrimeBudget
  linarith only [hN,globalHingeIntegral_le_certificate]

#print axioms primeWeightedKernelSumFrom_eventually_le
#print axioms hingeKernelSquareIntegral_tendsto_alpha
#print axioms primeWeightedKernelSumFrom_near_alpha_eventually_le
#print axioms exists_lower_endpoint_primeSum_lt_displayed
#print axioms primeWeightedKernelSumFrom_near_alpha_eventually_le_above
#print axioms exists_lower_endpoint_primeSum_lt_displayed_above
#print axioms exists_lower_endpoint_primeSum_le_budget

end GoldbachChowla.PublicSupplement.Fractional
