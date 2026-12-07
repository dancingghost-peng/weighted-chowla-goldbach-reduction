import GoldbachChowla.Analytic.ActualTailFromBV
import GoldbachChowla.Analytic.GYActualCenter
import GoldbachChowla.Analytic.WheelBVNormalization
import GoldbachChowla.Assembly.FlexibleBudget

/-! A one-sided ledger with the certified numerical density. This avoids
requiring an exact asymptotic with the larger integral density when only
a certified lower bound on the actual arithmetic mass is available.
The source-mass and full-prefix BV obligations remain explicit. -/

set_option autoImplicit false
noncomputable section
open Filter

namespace GoldbachChowla

theorem eventually_N_div_log_le_mainScale (s : Shell) (C ε : ℝ)
    (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      C * N / Real.log N ≤ ε * mainScale s N := by
  let d : ℝ := 2 * primeEulerProduct * (s.right - s.left)
  have hd : 0 < d := mul_pos (mul_pos (by norm_num) primeEulerProduct_pos)
    (sub_pos.mpr s.left_lt_right)
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (max 1 (C / (ε * d)))] with N hN
  have hL : 0 < Real.log (N : ℝ) :=
    lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hN)
  have hCL : C ≤ ε * d * Real.log N := by
    have hh := (div_le_iff₀ (mul_pos hε hd)).mp ((le_max_right _ _).trans hN)
    nlinarith only [hh]
  have hscale : d * (N : ℝ) ≤ mainScale s N := by
    have hh := mul_le_mul_of_nonneg_right (singularSeries_ge_base N)
      (mul_nonneg (sub_pos.mpr s.left_lt_right).le (Nat.cast_nonneg N))
    simpa only [d, mainScale, shellLength, mul_assoc] using hh
  calc
    _ ≤ (ε * d * Real.log N) * N / Real.log N :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCL (Nat.cast_nonneg N)) hL.le
    _ = ε * (d * N) := by field_simp [hL.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hscale hε.le

/-- The correction uses the actual signed reflected center. Its smallness
is unconditional and is not charged to a reflected-core assumption. -/
theorem actual_centerCorrection_eventually_small (s : Shell) (c : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    EventuallyEven (fun N =>
      |(singularSeries N + centerCoefficient (cutoff c N) N) *
        center (actualSource s) N| ≤ ε * mainScale s N) := by
  obtain ⟨N0, hc⟩ := actual_centerCoefficient_log_precision c 2
  have hsmall := eventually_N_div_log_le_mainScale s sourceUniformConstant ε
    sourceUniformConstant_pos.le hε
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp hsmall
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp (hlog.eventually_ge_atTop 1)
  refine ⟨max N0 (max N1 N2), ?_⟩
  intro N hN heven
  have hL : 0 < Real.log (N : ℝ) := by
    have hh := hN2 N (by omega)
    linarith
  have hh := actual_center_correction_abs_le s N (cutoff c N)
    ((Real.log N) ^ (-(2 : ℝ))) (hc N (by omega) heven)
  rw [add_comm (singularSeries N)]
  calc
    _ ≤ (Real.log N) ^ (-(2 : ℝ)) *
        (sourceUniformConstant * (N : ℝ) * Real.log N) := hh
    _ = sourceUniformConstant * N / Real.log N := by
      rw [Real.rpow_neg hL.le, Real.rpow_two]
      field_simp [hL.ne']
    _ ≤ _ := hN1 N (by omega)

/-- Only a one-sided mass lower bound is needed. In particular this does
not assert equality with the integral-density profile. -/
def ActualCertifiedMassLower (s : Shell) : Prop :=
  ∀ ε : ℝ, 0 < ε → EventuallyEven (fun N =>
    (certifiedDensity - ε) * shellLength s N ≤ plainMass (actualSource s) N)

def actualCertifiedLedgerError (s : Shell) (p : FixedParameters) (N : ℕ) : ℝ :=
  ordinaryLedgerError (actualSource s) (cutoff p.cutoffPow)
    singularSeries (shellLength s) certifiedDensity N

theorem actual_certified_finite_ledger (s : Shell) (p : FixedParameters) (N : ℕ)
    (hN : 3 ≤ N) (hK : cutoff p.cutoffPow N ≤ N) :
    evalFPrimePair (actualSource s) N = certifiedDensity * mainScale s N -
      Real.log N * actualCore s p N + actualCertifiedLedgerError s p N := by
  exact finite_ledger_with_error (actualSource s) (actualSource_unitSupport s)
    (cutoff p.cutoffPow) singularSeries (shellLength s) certifiedDensity N hK
    (log_ne_zero_of_three_le hN)

/-- For a fixed cutoff above the threshold, the ordinary ledger loss is
arbitrarily small if the actual source has the stated one-sided mass bound. -/
theorem actual_ledger_lower_of_mass_and_BV (s : Shell) (hBV : ActualFullPrefixBV s)
    (density : ℝ) (hmass : ∀ ε : ℝ, 0 < ε → EventuallyEven (fun N =>
      (density - ε) * shellLength s N ≤ plainMass (actualSource s) N)) :
    ∃ c0 : ℕ, ∀ p : FixedParameters, c0 ≤ p.cutoffPow →
      ∀ ε : ℝ, 0 < ε → EventuallyEven (fun N =>
        -ε * mainScale s N ≤ ordinaryLedgerError (actualSource s) (cutoff p.cutoffPow)
          singularSeries (shellLength s) density N) := by
  obtain ⟨c0, htail⟩ := actualSource_largeTail_log_precision_of_fullPrefixBV s hBV 1
  refine ⟨c0, ?_⟩
  intro p hp ε hε
  let η : ℝ := ε / 3
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨C, hC, htailp⟩ := htail p.cutoffPow hp
  have htailSmall := eventually_N_div_log_le_mainScale s C η hC.le hη
  have htailEven : EventuallyEven (fun N =>
      |largeTail (actualSource s) (cutoff p.cutoffPow N) N -
        singularSeries N * plainMass (actualSource s) N| ≤ η * mainScale s N) := by
    obtain ⟨N0, hh⟩ := eventually_atTop.mp (htailp.and htailSmall)
    refine ⟨N0, ?_⟩
    intro N hN heven
    obtain ⟨ht, hs⟩ := hh N hN
    have htN := ht heven
    rw [Real.rpow_one] at htN
    exact htN.trans hs
  have hcenter := actual_centerCorrection_eventually_small s p.cutoffPow η hη
  obtain ⟨N0, hall⟩ := EventuallyEven.and htailEven
    (EventuallyEven.and (hmass η hη) hcenter)
  refine ⟨N0, ?_⟩
  intro N hN heven
  obtain ⟨ht, hm, hc⟩ := hall N hN heven
  have htailLower := (neg_le_abs _).trans ht
  have hcenterLower := (neg_le_abs _).trans hc
  have hmassLower := mul_le_mul_of_nonneg_left hm (singularSeries_pos N).le
  unfold ordinaryLedgerError mainScale at *
  dsimp [η] at htailLower hcenterLower hmassLower
  nlinarith only [htailLower, hcenterLower, hmassLower]

/-- The original ledger bound is the fixed-precision specialization. -/
theorem actual_certified_ledger_lower_of_mass_and_BV
    (s : Shell) (hBV : ActualFullPrefixBV s) (hmass : ActualCertifiedMassLower s) :
    ∃ c0 : ℕ, ∀ p : FixedParameters, c0 ≤ p.cutoffPow →
      EventuallyEven (fun N =>
        -(1 / 10000) * mainScale s N ≤ actualCertifiedLedgerError s p N) := by
  obtain ⟨c0, hledger⟩ := actual_ledger_lower_of_mass_and_BV s hBV certifiedDensity hmass
  exact ⟨c0, fun p hp => hledger p hp (1 / 10000) (by norm_num)⟩

def certifiedOrdinaryInputs_of_ledger_lower (s : Shell) (p : FixedParameters)
    (hledger : EventuallyEven (fun N =>
      -(1 / 10000) * mainScale s N ≤ actualCertifiedLedgerError s p N)) :
    OrdinaryClosureInputs (actualSource s) (cutoff p.cutoffPow)
      singularSeries (actualBudget s p) s where
  density := certifiedDensity
  density_lower := le_rfl
  error := actualCertifiedLedgerError s p
  estimates := by
    have hw : 0 < p.wheelPow := by have := p.wheel_gt_two; omega
    have hnorm := eventuallyEven_wheelBudget_normalization_upper s p.wheelPow hw
    apply EventuallyEven.mono (EventuallyEven.and (EventuallyEven.and hnorm hledger)
      (EventuallyEven.and (eventuallyEven_cutoff_preconditions p.cutoffPow)
        (eventuallyEven_mainScale_pos s)))
    intro N h
    obtain ⟨⟨hn, he⟩, ⟨hN, _, _, hK⟩, hP⟩ := h
    exact ⟨hP, actual_certified_finite_ledger s p N hN hK,
      actualSource_primePair_le s N, hn, he⟩

/-- The remaining ordinary assumptions are named actual statements, not
an arbitrary caller-supplied ledger. The core uses this same fixed `p`. -/
theorem actual_one_fifth_reduction_of_mass_and_BV
    (s : Shell) (hBV : ActualFullPrefixBV s) (hmass : ActualCertifiedMassLower s) :
    ∃ c0 : ℕ, ∀ p : FixedParameters, c0 ≤ p.cutoffPow →
      (EventuallyEven (fun N => actualCore s p N ≤ actualBudget s p N / 5)) →
      EventuallyEven (fun N =>
        (1 / 30 : ℝ) * mainScale s N ≤ primePairMass s N ∧
        0 < primePairMass s N ∧ Represents N) := by
  obtain ⟨c0, hledger⟩ := actual_certified_ledger_lower_of_mass_and_BV s hBV hmass
  refine ⟨c0, ?_⟩
  intro p hp hcore
  apply core_flexible_budget_implies_eventual_prime_pairs (actualSource s)
    (cutoff p.cutoffPow) singularSeries (actualBudget s p) s
    (certifiedOrdinaryInputs_of_ledger_lower s p (hledger p hp)) (1 / 5) (1 / 30)
    (by norm_num) (by norm_num)
    (le_of_lt certifiedDensity_one_fifth_budget_margin)
  apply EventuallyEven.mono hcore
  intro N hN
  simpa only [actualCore, div_eq_mul_inv, mul_comm, one_mul] using hN

end GoldbachChowla
