import GoldbachChowla.Analytic.SourceGlobalGridCenter
import GoldbachChowla.Analytic.ActualTailFromBV

/-! Equivalence of the actual unit-sample and full-prefix BV obligations.

The nonunit center correction is proved negligible in SourceGlobalGridCenter,
so neither direction assumes an extra center estimate.  This does not prove
either of the two BV obligations: the actual finite-label source distribution
remains a separate theorem to construct.
-/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators

namespace GoldbachChowla

def ActualUnitSamplePrefixBV (s : Shell) : Prop :=
  ∀ A : ℕ, ∃ b : ℝ, 0 ≤ b ∧ ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, Even N → ∀ Q : ℕ,
      (Q : ℝ) ≤ Real.sqrt N / (Real.log N) ^ b →
      (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => q.Coprime N),
        unitSampleSourcePrefixMaxError (actualSource s) N q) ≤
          C * N / (Real.log N) ^ A

theorem sourceGlobalGrid_bv_range_le_target (N Q : ℕ) (b : ℝ)
    (hb : 0 ≤ b) (hN : 1 ≤ N) (hL : 1 ≤ Real.log (N : ℝ))
    (hQ : (Q : ℝ) ≤ Real.sqrt N / (Real.log N) ^ b) : Q ≤ N := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hLp : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hL
  have hpow : 1 ≤ (Real.log (N : ℝ)) ^ b := Real.one_le_rpow hL hb
  have hpowpos : 0 < (Real.log (N : ℝ)) ^ b :=
    Real.rpow_pos_of_pos hLp b
  have hsqrt : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨Nat.cast_nonneg N, ?_⟩
    nlinarith [mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
      (sub_nonneg.mpr hNr)]
  have hdiv : Real.sqrt (N : ℝ) / (Real.log N) ^ b ≤ Real.sqrt (N : ℝ) := by
    apply (div_le_iff₀ hpowpos).mpr
    exact le_mul_of_one_le_right (Real.sqrt_nonneg _) hpow
  exact_mod_cast hQ.trans (hdiv.trans hsqrt)

theorem actualFullPrefixBV_of_unitSamplePrefixBV (s : Shell)
    (hBV : ActualUnitSamplePrefixBV s) : ActualFullPrefixBV s := by
  intro A
  obtain ⟨b, hb, C, hC, havg⟩ := hBV A
  obtain ⟨D, hD, hcenter⟩ := actualSource_prefix_center_average_log_precision s A
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨b, hb, C + D, by positivity, ?_⟩
  filter_upwards [havg, hcenter, eventually_ge_atTop (1 : ℕ),
    hlog.eventually_ge_atTop 1] with N hN hc hN1 hL
  intro heven Q hQ
  let S := (Finset.Icc 1 Q).filter (fun q => q.Coprime N)
  have hQN := sourceGlobalGrid_bv_range_le_target N Q b hb hN1 hL hQ
  have hS : S ⊆ Finset.Icc 1 N := by
    intro q hq
    have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    exact Finset.mem_Icc.mpr ⟨hi.1, hi.2.trans hQN⟩
  have hunit : (∑ q ∈ S, unitSampleSourcePrefixMaxError (actualSource s) N q) ≤
      C * N / (Real.log N) ^ A := hN heven Q hQ
  have hcorr := hc S hS
  change (∑ q ∈ S, fullSourcePrefixMaxError (actualSource s) N q) ≤ _
  calc
    _ ≤ ∑ q ∈ S, (unitSampleSourcePrefixMaxError (actualSource s) N q +
        sourceNonunitMass s N q / (q.totient : ℝ)) :=
      Finset.sum_le_sum (fun q _ => actualSource_fullPrefixMaxError_le_unitSample s N q)
    _ = (∑ q ∈ S, unitSampleSourcePrefixMaxError (actualSource s) N q) +
        (∑ q ∈ S, sourceNonunitMass s N q / (q.totient : ℝ)) :=
      Finset.sum_add_distrib
    _ ≤ C * N / (Real.log N) ^ A + D * N / (Real.log N) ^ A :=
      add_le_add hunit hcorr
    _ = (C + D) * N / (Real.log N) ^ A := by ring

theorem actualUnitSamplePrefixBV_of_fullPrefixBV (s : Shell)
    (hBV : ActualFullPrefixBV s) : ActualUnitSamplePrefixBV s := by
  intro A
  obtain ⟨b, hb, C, hC, havg⟩ := hBV A
  obtain ⟨D, hD, hcenter⟩ := actualSource_prefix_center_average_log_precision s A
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨b, hb, C + D, by positivity, ?_⟩
  filter_upwards [havg, hcenter, eventually_ge_atTop (1 : ℕ),
    hlog.eventually_ge_atTop 1] with N hN hc hN1 hL
  intro heven Q hQ
  let S := (Finset.Icc 1 Q).filter (fun q => q.Coprime N)
  have hQN := sourceGlobalGrid_bv_range_le_target N Q b hb hN1 hL hQ
  have hS : S ⊆ Finset.Icc 1 N := by
    intro q hq
    have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    exact Finset.mem_Icc.mpr ⟨hi.1, hi.2.trans hQN⟩
  have hfull : (∑ q ∈ S, fullSourcePrefixMaxError (actualSource s) N q) ≤
      C * N / (Real.log N) ^ A := hN heven Q hQ
  have hcorr := hc S hS
  change (∑ q ∈ S, unitSampleSourcePrefixMaxError (actualSource s) N q) ≤ _
  calc
    _ ≤ ∑ q ∈ S, (fullSourcePrefixMaxError (actualSource s) N q +
        sourceNonunitMass s N q / (q.totient : ℝ)) :=
      Finset.sum_le_sum (fun q _ => actualSource_unitSamplePrefixMaxError_le_full s N q)
    _ = (∑ q ∈ S, fullSourcePrefixMaxError (actualSource s) N q) +
        (∑ q ∈ S, sourceNonunitMass s N q / (q.totient : ℝ)) :=
      Finset.sum_add_distrib
    _ ≤ C * N / (Real.log N) ^ A + D * N / (Real.log N) ^ A :=
      add_le_add hfull hcorr
    _ = (C + D) * N / (Real.log N) ^ A := by ring

theorem actualFullPrefixBV_iff_unitSamplePrefixBV (s : Shell) :
    ActualFullPrefixBV s ↔ ActualUnitSamplePrefixBV s :=
  ⟨actualUnitSamplePrefixBV_of_fullPrefixBV s,
    actualFullPrefixBV_of_unitSamplePrefixBV s⟩

end GoldbachChowla
