import Fractional.SieveLevelSchedule

/-! The actual schedule remains below every fixed roughness scale
whose logarithmic exponent is larger than half the H exponent. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace GoldbachChowla.PublicSupplement.Fractional

theorem affineSieveLevel_below_rough {α β eta : ℝ}
    (heta : 0 < eta) (hgap : β/2 < α) :
    ∀ᶠ N : ℕ in atTop, ∀ H : ℝ, 0 < H → Real.log H ≤ β*Real.log N →
      (affineSieveLevel N H : ℝ) < (eta*(N : ℝ))^α := by
  have hdiff : 0 < α-β/2 := sub_pos.mpr hgap
  have hnlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hnlog.eventually_ge_atTop
      (max 1 ((|α*Real.log eta|+1)/(α-β/2))), eventually_ge_atTop 1]
    with N hLN hN
  intro H hH hHupp
  have hL : 1 ≤ Real.log N := (le_max_left _ _).trans hLN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hbase : 0 < eta*(N : ℝ) := mul_pos heta hNpos
  by_cases hRzero : affineSieveLevel N H = 0
  · simpa only [hRzero,Nat.cast_zero] using Real.rpow_pos_of_pos hbase α
  · have hR : 1 ≤ affineSieveLevel N H := by omega
    have hRpos : (0 : ℝ) < affineSieveLevel N H := by exact_mod_cast hR
    have hupp := sieveLevel_log_upper H (Real.log N) hH hL hR
    have hthreshold : |α*Real.log eta|+1 ≤ (α-β/2)*Real.log N := by
      have hh := (le_max_right 1 ((|α*Real.log eta|+1)/(α-β/2))).trans hLN
      have hm := (div_le_iff₀ hdiff).mp hh
      nlinarith only [hm]
    apply (Real.log_lt_log_iff hRpos (Real.rpow_pos_of_pos hbase α)).mp
    rw [Real.log_rpow hbase, Real.log_mul heta.ne' hNpos.ne']
    have hc := neg_abs_le (α*Real.log eta)
    change Real.log (sieveLevelOf H (Real.log N)) < _
    nlinarith only [hupp,hHupp,hthreshold,hc]

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.affineSieveLevel_below_rough
