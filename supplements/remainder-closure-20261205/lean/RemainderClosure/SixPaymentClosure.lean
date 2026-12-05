import RemainderClosure.ActualSixPayments
import RemainderClosure.BudgetConstants

/-!
# Conditional closure for the literal six payments

All six analytic upper estimates below are hypotheses on the original finite
arithmetic sums. They are not replaced by six scalar prices in the definition
of the remainder. The stronger arithmetic mass is supplied internally in the
.1113 channel; the .1159 channel additionally assumes the newer paper mass.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla.RemainderClosure

def sixPrice (i : Fin 6) : ℝ :=
  match i.val with
  | 0 => 35326944368 / 1000000000000
  | 1 => 15581874558 / 1000000000000
  | 2 => 874863 / 83333000
  | 3 => 6759 / 8782400
  | 4 => 24383 / 387072
  | _ => 0

/-- The six paper price estimates, retained as six visible analytic inputs. -/
def SixPaymentBounds (s : Shell) (p : FixedParameters) : Prop :=
  ∀ i : Fin 6, ScaledUpperAt s (actualPayment s p i) (sixPrice i)

theorem six_price_total :
    sixPrice 0 + sixPrice 1 + sixPrice 2 + sixPrice 3 + sixPrice 4 + sixPrice 5 =
      paidPriceUpper := by
  norm_num [sixPrice, paidPriceUpper]

theorem actualPaidSix_expansion (s : Shell) (p : FixedParameters) :
    (fun N => actualPayment s p 0 N + actualPayment s p 1 N + actualPayment s p 2 N +
      actualPayment s p 3 N + actualPayment s p 4 N + actualPayment s p 5 N) =
    actualPaidSix s p := by
  funext N
  simp [actualPaidSix, Fin.sum_univ_succ, add_assoc]

theorem actual_paid_six_upper (s : Shell) (p : FixedParameters)
    (h : SixPaymentBounds s p) :
    ScaledUpperAt s (actualPaidSix s p) paidPriceUpper := by
  have hall := (((((h 0).add (h 1)).add (h 2)).add (h 3)).add (h 4)).add (h 5)
  simpa only [actualPaidSix_expansion, six_price_total] using hall

theorem actual_six_remainder_eq_residual (s : Shell) (p : FixedParameters) :
    actualSixRemainder s p = actualResidual s p (actualPaidSix s p) := rfl

/-- Eventual Goldbach follows from six actual price estimates and the .1113
bound for their exact remainder. This does not prove those analytic bounds. -/
theorem goldbach_of_actual_six_remainder_1113 (s : Shell) :
    ∃ c0 : ℕ, ∀ p : FixedParameters, c0 ≤ p.cutoffPow →
      SixPaymentBounds s p →
      EventuallyEven (fun N => actualSixRemainder s p N ≤
        (1113 / 10000 : ℝ) * mainScale s N / Real.log N) →
      EventuallyEven (fun N => 0 < primePairMass s N ∧ Represents N) := by
  obtain ⟨c0, hclose⟩ := goldbach_of_1113_residual s
  refine ⟨c0, ?_⟩
  intro p hp hprices hR
  exact hclose p hp (actualPaidSix s p) (actual_paid_six_upper s p hprices) hR

/-- The .1159 allowance has the newer paper mass as an additional premise. -/
theorem goldbach_of_actual_six_remainder_1159 (s : Shell)
    (hmass : ActualMassLowerAt s paperMassDensity) :
    ∃ c0 : ℕ, ∀ p : FixedParameters, c0 ≤ p.cutoffPow →
      SixPaymentBounds s p →
      EventuallyEven (fun N => actualSixRemainder s p N ≤
        (1159 / 10000 : ℝ) * mainScale s N / Real.log N) →
      EventuallyEven (fun N => 0 < primePairMass s N ∧ Represents N) := by
  obtain ⟨c0, hclose⟩ := goldbach_of_1159_residual s hmass
  refine ⟨c0, ?_⟩
  intro p hp hprices hR
  exact hclose p hp (actualPaidSix s p) (actual_paid_six_upper s p hprices) hR

theorem actual_after_eq_augmented_residual (s : Shell) (p : FixedParameters)
    (region5 region6 : ℕ → ℕ → Prop) (N : ℕ) :
    actualRemainderAfter s p region5 region6 N =
      actualResidual s p
        (augmentedPaid (actualPaidSix s p)
          (actualAdditionalPartnerSum s p region5) (actualAdditionalPartnerSum s p region6)) N := by
  unfold actualRemainderAfter actualSixRemainder actualResidual augmentedPaid
  ring

/-- Further regions are removed as signed arithmetic sums. Their analytic
prices and the remaining .0498 estimate are all separate explicit inputs. -/
theorem goldbach_of_actual_after_0498 (s : Shell) :
    ∃ c0 : ℕ, ∀ p : FixedParameters, c0 ≤ p.cutoffPow →
      ∀ region5 region6 : ℕ → ℕ → Prop,
        SixPaymentBounds s p →
        ScaledUpperAt s (actualAdditionalPartnerSum s p region5) fivePartnerPrice →
        ScaledUpperAt s (actualAdditionalPartnerSum s p region6) sixSmallPartnerPrice →
        EventuallyEven (fun N => actualRemainderAfter s p region5 region6 N ≤
          (498 / 10000 : ℝ) * mainScale s N / Real.log N) →
        EventuallyEven (fun N => 0 < primePairMass s N ∧ Represents N) := by
  obtain ⟨c0, hclose⟩ := goldbach_of_0498_augmented_residual s
  refine ⟨c0, ?_⟩
  intro p hp region5 region6 hprices h5 h6 hR
  apply hclose p hp (actualPaidSix s p)
    (actualAdditionalPartnerSum s p region5) (actualAdditionalPartnerSum s p region6)
    (actual_paid_six_upper s p hprices) h5 h6
  simpa only [actual_after_eq_augmented_residual] using hR

theorem goldbach_of_actual_after_0544 (s : Shell)
    (hmass : ActualMassLowerAt s paperMassDensity) :
    ∃ c0 : ℕ, ∀ p : FixedParameters, c0 ≤ p.cutoffPow →
      ∀ region5 region6 : ℕ → ℕ → Prop,
        SixPaymentBounds s p →
        ScaledUpperAt s (actualAdditionalPartnerSum s p region5) fivePartnerPrice →
        ScaledUpperAt s (actualAdditionalPartnerSum s p region6) sixSmallPartnerPrice →
        EventuallyEven (fun N => actualRemainderAfter s p region5 region6 N ≤
          (544 / 10000 : ℝ) * mainScale s N / Real.log N) →
        EventuallyEven (fun N => 0 < primePairMass s N ∧ Represents N) := by
  obtain ⟨c0, hclose⟩ := goldbach_of_0544_augmented_residual s hmass
  refine ⟨c0, ?_⟩
  intro p hp region5 region6 hprices h5 h6 hR
  apply hclose p hp (actualPaidSix s p)
    (actualAdditionalPartnerSum s p region5) (actualAdditionalPartnerSum s p region6)
    (actual_paid_six_upper s p hprices) h5 h6
  simpa only [actual_after_eq_augmented_residual] using hR

/-- The paper's two particular composite families, with the original unpaid
intersection. Their .008 and .0535 prices remain analytic hypotheses. -/
theorem goldbach_of_actual_F5F6_remainder_0498 (s : Shell) :
    ∃ c0 : ℕ, ∀ p : FixedParameters, c0 ≤ p.cutoffPow →
      SixPaymentBounds s p →
      ScaledUpperAt s (actualF5PartnerSum s p) fivePartnerPrice →
      ScaledUpperAt s (actualF6PartnerSum s p) sixSmallPartnerPrice →
      EventuallyEven (fun N => actualF5F6Remainder s p N ≤
        (498 / 10000 : ℝ) * mainScale s N / Real.log N) →
      EventuallyEven (fun N => 0 < primePairMass s N ∧ Represents N) := by
  obtain ⟨c0, hclose⟩ := goldbach_of_actual_after_0498 s
  exact ⟨c0, fun p hp hprices h5 h6 hR =>
    hclose p hp (F5Region p) (F6Region p) hprices h5 h6 hR⟩

theorem goldbach_of_actual_F5F6_remainder_0544 (s : Shell)
    (hmass : ActualMassLowerAt s paperMassDensity) :
    ∃ c0 : ℕ, ∀ p : FixedParameters, c0 ≤ p.cutoffPow →
      SixPaymentBounds s p →
      ScaledUpperAt s (actualF5PartnerSum s p) fivePartnerPrice →
      ScaledUpperAt s (actualF6PartnerSum s p) sixSmallPartnerPrice →
      EventuallyEven (fun N => actualF5F6Remainder s p N ≤
        (544 / 10000 : ℝ) * mainScale s N / Real.log N) →
      EventuallyEven (fun N => 0 < primePairMass s N ∧ Represents N) := by
  obtain ⟨c0, hclose⟩ := goldbach_of_actual_after_0544 s hmass
  exact ⟨c0, fun p hp hprices h5 h6 hR =>
    hclose p hp (F5Region p) (F6Region p) hprices h5 h6 hR⟩

def d3StripPrice : ℝ := 53 / 2000

def actualPaidF5F6D3Strip (s : Shell) (p : FixedParameters) (N : ℕ) : ℝ :=
  actualPaidSix s p N + actualF5PartnerSum s p N + actualF6PartnerSum s p N +
    actualD3StripPayment s p N

theorem actual_after_strip_eq_residual (s : Shell) (p : FixedParameters) (N : ℕ) :
    actualAfterF5F6D3StripRemainder s p N =
      actualResidual s p (actualPaidF5F6D3Strip s p) N := by
  unfold actualAfterF5F6D3StripRemainder actualF5F6Remainder actualRemainderAfter
    actualSixRemainder actualResidual actualPaidF5F6D3Strip
    actualF5PartnerSum actualF6PartnerSum
  ring

theorem actual_paid_five_six_strip_upper (s : Shell) (p : FixedParameters)
    (hprices : SixPaymentBounds s p)
    (h5 : ScaledUpperAt s (actualF5PartnerSum s p) fivePartnerPrice)
    (h6 : ScaledUpperAt s (actualF6PartnerSum s p) sixSmallPartnerPrice)
    (hstrip : ScaledUpperAt s (actualD3StripPayment s p) d3StripPrice) :
    ScaledUpperAt s (actualPaidF5F6D3Strip s p) (augmentedPaidPrice + d3StripPrice) := by
  exact (((actual_paid_six_upper s p hprices).add h5).add h6).add hstrip

/-- Optional additional positive D3 strip cost. The .0265 price is an explicit
analytic premise; it is never obtained by subtracting two covering bounds. -/
theorem goldbach_of_actual_F5F6_D3strip_0233 (s : Shell) :
    ∃ c0 : ℕ, ∀ p : FixedParameters, c0 ≤ p.cutoffPow →
      SixPaymentBounds s p →
      ScaledUpperAt s (actualF5PartnerSum s p) fivePartnerPrice →
      ScaledUpperAt s (actualF6PartnerSum s p) sixSmallPartnerPrice →
      ScaledUpperAt s (actualD3StripPayment s p) d3StripPrice →
      EventuallyEven (fun N => actualAfterF5F6D3StripRemainder s p N ≤
        (233 / 10000 : ℝ) * mainScale s N / Real.log N) →
      EventuallyEven (fun N => 0 < primePairMass s N ∧ Represents N) := by
  obtain ⟨c0, hclose⟩ := goldbach_of_lean_mass_native_residual_upper s
  refine ⟨c0, ?_⟩
  intro p hp hprices h5 h6 hstrip hR
  have hgap : augmentedPaidPrice + d3StripPrice + (233 / 10000 : ℝ) <
      leanMassDensity := by
    norm_num [augmentedPaidPrice, paidPriceUpper, fivePartnerPrice,
      sixSmallPartnerPrice, d3StripPrice, leanMassDensity]
  have hres := hclose p hp (actualPaidF5F6D3Strip s p)
    (augmentedPaidPrice + d3StripPrice) (233 / 10000)
    (actual_paid_five_six_strip_upper s p hprices h5 h6 hstrip)
    (by simpa only [actual_after_strip_eq_residual] using hR) hgap
  exact EventuallyEven.mono hres (fun N hN => hN.2)

theorem goldbach_of_actual_F5F6_D3strip_0279 (s : Shell)
    (hmass : ActualMassLowerAt s paperMassDensity) :
    ∃ c0 : ℕ, ∀ p : FixedParameters, c0 ≤ p.cutoffPow →
      SixPaymentBounds s p →
      ScaledUpperAt s (actualF5PartnerSum s p) fivePartnerPrice →
      ScaledUpperAt s (actualF6PartnerSum s p) sixSmallPartnerPrice →
      ScaledUpperAt s (actualD3StripPayment s p) d3StripPrice →
      EventuallyEven (fun N => actualAfterF5F6D3StripRemainder s p N ≤
        (279 / 10000 : ℝ) * mainScale s N / Real.log N) →
      EventuallyEven (fun N => 0 < primePairMass s N ∧ Represents N) := by
  obtain ⟨c0, hclose⟩ := goldbach_of_native_residual_upper s paperMassDensity hmass
  refine ⟨c0, ?_⟩
  intro p hp hprices h5 h6 hstrip hR
  have hgap : augmentedPaidPrice + d3StripPrice + (279 / 10000 : ℝ) <
      paperMassDensity := by
    norm_num [augmentedPaidPrice, paidPriceUpper, fivePartnerPrice,
      sixSmallPartnerPrice, d3StripPrice, paperMassDensity]
  have hres := hclose p hp (actualPaidF5F6D3Strip s p)
    (augmentedPaidPrice + d3StripPrice) (279 / 10000)
    (actual_paid_five_six_strip_upper s p hprices h5 h6 hstrip)
    (by simpa only [actual_after_strip_eq_residual] using hR) hgap
  exact EventuallyEven.mono hres (fun N hN => hN.2)

/-- Passing from an eventual theorem to every even integer at least four
requires a checked finite interval below the same threshold. -/
theorem goldbach_all_of_eventual_and_finite
    (N0 : ℕ)
    (hlarge : ∀ N : ℕ, N0 ≤ N → Even N → Represents N)
    (hfinite : ∀ N : ℕ, 4 ≤ N → N < N0 → Even N → Represents N) :
    ∀ N : ℕ, 4 ≤ N → Even N → Represents N := by
  intro N hN heven
  by_cases hge : N0 ≤ N
  · exact hlarge N hge heven
  · exact hfinite N hN (by omega) heven

end GoldbachChowla.RemainderClosure
