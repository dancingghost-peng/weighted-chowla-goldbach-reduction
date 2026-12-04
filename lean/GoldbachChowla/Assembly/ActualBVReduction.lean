import GoldbachChowla.Analytic.SourceCertifiedGlobalMass
import GoldbachChowla.Analytic.SourceGlobalGridBVTransfer

/-! The certified arithmetic mass is now a proved theorem. These
reductions retain the actual-source BV obligation and the intended
reflected-core hypothesis, at the same fixed cutoff. They are not the
final reduction with all ordinary analytic obligations discharged. -/

set_option autoImplicit false
noncomputable section

namespace GoldbachChowla

theorem actual_one_fifth_reduction_of_unitSampleBV (s : Shell)
    (hBV : ActualUnitSamplePrefixBV s) :
    ∃ c0 : ℕ, ∀ p : FixedParameters, c0 ≤ p.cutoffPow →
      (EventuallyEven (fun N => actualCore s p N ≤ actualBudget s p N / 5)) →
      EventuallyEven (fun N =>
        (1 / 30 : ℝ) * mainScale s N ≤ primePairMass s N ∧
        0 < primePairMass s N ∧ Represents N) :=
  actual_one_fifth_reduction_of_mass_and_BV s
    (actualFullPrefixBV_of_unitSamplePrefixBV s hBV)
    (actualCertifiedMassLower_unconditional s)

theorem actual_one_thirtieth_reduction_of_unitSampleBV (s : Shell)
    (hBV : ActualUnitSamplePrefixBV s) :
    ∃ c0 : ℕ, ∀ p : FixedParameters, c0 ≤ p.cutoffPow →
      ActualCoreBudget s p →
      EventuallyEven (fun N =>
        (1 / 5 : ℝ) * mainScale s N ≤ primePairMass s N ∧
        0 < primePairMass s N ∧ Represents N) := by
  obtain ⟨c0, hledger⟩ := actual_certified_ledger_lower_of_mass_and_BV s
    (actualFullPrefixBV_of_unitSamplePrefixBV s hBV)
    (actualCertifiedMassLower_unconditional s)
  refine ⟨c0, ?_⟩
  intro p hp hcore
  apply core_upper_implies_eventual_prime_pairs (actualSource s) (cutoff p.cutoffPow)
    singularSeries (actualBudget s p) s
    (certifiedOrdinaryInputs_of_ledger_lower s p (hledger p hp))
  apply EventuallyEven.mono hcore
  intro N hN
  simpa only [actualCore, div_eq_mul_inv, one_mul, mul_comm] using hN

end GoldbachChowla
