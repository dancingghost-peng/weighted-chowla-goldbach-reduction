import GoldbachChowla

/-! Official-build terminal checks. The root deliberately does not import
this reverse-importing tooling module. The complete environment inventory
and every owned declaration's axiom closure are checked by scripts/audit.py. -/

set_option autoImplicit false

#check GoldbachChowla.actual_finite_ledger
#check GoldbachChowla.actual_density_integrable
#check GoldbachChowla.actual_density_lower
#check GoldbachChowla.weight_sign
#check GoldbachChowla.actualUnitSamplePrefixBV_unconditional
#check GoldbachChowla.actualFullPrefixBV_unconditional
#check GoldbachChowla.goldbach_of_one_fifth_weighted_reflection_budget
#check GoldbachChowla.goldbach_mass_of_one_thirtieth_weighted_reflection_budget

#print GoldbachChowla.ActualCoreBudget
#print axioms GoldbachChowla.actualUnitSamplePrefixBV_unconditional
#print axioms GoldbachChowla.actualFullPrefixBV_unconditional
#print axioms GoldbachChowla.goldbach_of_one_fifth_weighted_reflection_budget
#print axioms GoldbachChowla.goldbach_mass_of_one_thirtieth_weighted_reflection_budget

example (s : GoldbachChowla.Shell) : GoldbachChowla.ActualUnitSamplePrefixBV s :=
  GoldbachChowla.actualUnitSamplePrefixBV_unconditional s

example (s : GoldbachChowla.Shell) : GoldbachChowla.ActualFullPrefixBV s :=
  GoldbachChowla.actualFullPrefixBV_unconditional s

example (s : GoldbachChowla.Shell) :
    ∃ c0 : ℕ, ∀ p : GoldbachChowla.FixedParameters, c0 ≤ p.cutoffPow →
      (GoldbachChowla.EventuallyEven (fun N =>
        GoldbachChowla.actualCore s p N ≤ GoldbachChowla.actualBudget s p N / 5)) →
      GoldbachChowla.EventuallyEven (fun N =>
        (1 / 30 : ℝ) * GoldbachChowla.mainScale s N ≤ GoldbachChowla.primePairMass s N ∧
        0 < GoldbachChowla.primePairMass s N ∧ GoldbachChowla.Represents N) :=
  GoldbachChowla.goldbach_of_one_fifth_weighted_reflection_budget s

example (s : GoldbachChowla.Shell) :
    ∃ c0 : ℕ, ∀ p : GoldbachChowla.FixedParameters, c0 ≤ p.cutoffPow →
      GoldbachChowla.ActualCoreBudget s p →
      GoldbachChowla.EventuallyEven (fun N =>
        (1 / 5 : ℝ) * GoldbachChowla.mainScale s N ≤ GoldbachChowla.primePairMass s N ∧
        0 < GoldbachChowla.primePairMass s N ∧ GoldbachChowla.Represents N) :=
  GoldbachChowla.goldbach_mass_of_one_thirtieth_weighted_reflection_budget s
