import GoldbachChowla.Assembly.WeightedReflectionReduction
import GoldbachChowla.Reflection.YWindowClosure

/-! The variable one-sided wheel budget for the actual reflected kernel. -/

set_option autoImplicit false
noncomputable section

namespace GoldbachChowla

/-- Every positive coefficient below the gap between the sharpened actual
source mass and a fixed one-sided wheel budget is attained eventually.
The source, wheel and reflected cutoff use the same fixed parameters as
the two original budget theorems. -/
theorem goldbach_of_weighted_reflection_budget_with_margin (s : Shell) :
    ∃ c0 : ℕ, ∀ p : FixedParameters, c0 ≤ p.cutoffPow →
      ∀ b κ : ℝ, 0 ≤ b → 0 < κ → b + κ < YWindow.leanMassDensity →
        EventuallyEven (fun N => actualCore s p N ≤ b * actualBudget s p N) →
        EventuallyEven (fun N =>
          κ * mainScale s N ≤ primePairMass s N ∧
          0 < primePairMass s N ∧ Represents N) := by
  obtain ⟨c0, hledger⟩ := actual_ledger_lower_of_mass_and_BV s
    (actualFullPrefixBV_unconditional s) YWindow.leanMassDensity
    (fun _ hε => YWindow.actual_mass_lower s hε)
  refine ⟨c0, ?_⟩
  intro p hp b κ hb hκ hmargin hcore
  let ε := (YWindow.leanMassDensity - (b + κ)) / (2 * (b + 1))
  have hdenom : 0 < 2 * (b + 1) := by positivity
  have hε : 0 < ε := div_pos (sub_pos.mpr hmargin) hdenom
  have hgap : ε * (2 * (b + 1)) = YWindow.leanMassDensity - (b + κ) :=
    div_mul_cancel₀ _ hdenom.ne'
  have hnet : κ ≤ YWindow.leanMassDensity - b * (1 + ε) - ε := by
    nlinarith only [hgap, hmargin]
  have hwheel : 0 < p.wheelPow := by have := p.wheel_gt_two; omega
  have hnorm := eventuallyEven_wheelBudget_normalization_upper_at s p.wheelPow hwheel ε hε
  have hordinary := EventuallyEven.and (hledger p hp ε hε) hnorm
  have hpositive := EventuallyEven.and (eventuallyEven_cutoff_preconditions p.cutoffPow)
    (eventuallyEven_mainScale_pos s)
  apply EventuallyEven.mono (EventuallyEven.and hordinary (EventuallyEven.and hcore hpositive))
  intro N hN
  obtain ⟨⟨herr, hnormN⟩, hcoreN, ⟨_, hL, _, hK⟩, hP⟩ := hN
  have hfinite := finite_ledger_with_error (actualSource s) (actualSource_unitSupport s)
    (cutoff p.cutoffPow) singularSeries (shellLength s) YWindow.leanMassDensity N hK hL
  change evalFPrimePair (actualSource s) N = YWindow.leanMassDensity * mainScale s N -
    Real.log N * actualCore s p N + ordinaryLedgerError (actualSource s)
      (cutoff p.cutoffPow) singularSeries (shellLength s) YWindow.leanMassDensity N at hfinite
  have hcoreCost := mul_le_mul_of_nonneg_left hcoreN (Real.log_natCast_nonneg N)
  change Real.log N * actualCore s p N ≤ Real.log N * (b * wheelBudget s p.wheelPow N)
    at hcoreCost
  have hnormCost := mul_le_mul_of_nonneg_left hnormN hb
  have hnetMass := mul_le_mul_of_nonneg_right hnet hP.le
  have hminorant := actualSource_primePair_le s N
  have hmass : κ * mainScale s N ≤ primePairMass s N := by
    nlinarith only [herr, hfinite, hcoreCost, hnormCost, hnetMass, hminorant]
  have hpos := (mul_pos hκ hP).trans_le hmass
  exact ⟨hmass, hpos, represents_of_positive_mass s N hpos⟩

end GoldbachChowla
