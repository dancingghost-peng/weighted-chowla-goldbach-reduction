import GoldbachChowla.Analytic.ActualSourcePrefixBV
import GoldbachChowla.Assembly.ActualBVReduction

/-! The actual weighted-reflection reduction, with ordinary source BV
and certified arithmetic mass proved internally. The only remaining
arithmetic hypothesis is the stated budget at the same fixed cutoff. -/

set_option autoImplicit false
noncomputable section

namespace GoldbachChowla

theorem goldbach_of_one_fifth_weighted_reflection_budget (s : Shell) :
    ∃ c0 : ℕ, ∀ p : FixedParameters, c0 ≤ p.cutoffPow →
      (EventuallyEven (fun N => actualCore s p N ≤ actualBudget s p N / 5)) →
      EventuallyEven (fun N =>
        (1 / 30 : ℝ) * mainScale s N ≤ primePairMass s N ∧
        0 < primePairMass s N ∧ Represents N) :=
  actual_one_fifth_reduction_of_unitSampleBV s (actualUnitSamplePrefixBV_unconditional s)

theorem goldbach_mass_of_one_thirtieth_weighted_reflection_budget (s : Shell) :
    ∃ c0 : ℕ, ∀ p : FixedParameters, c0 ≤ p.cutoffPow →
      ActualCoreBudget s p →
      EventuallyEven (fun N =>
        (1 / 5 : ℝ) * mainScale s N ≤ primePairMass s N ∧
        0 < primePairMass s N ∧ Represents N) :=
  actual_one_thirtieth_reduction_of_unitSampleBV s (actualUnitSamplePrefixBV_unconditional s)

end GoldbachChowla
