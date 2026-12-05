import RemainderClosure.SharpenedMass

/-!
# Exact sufficient budget constants

The rational comparisons below are kernel proofs. They do not prove any
analytic paid-cost estimate or any upper bound for the actual remainder.
The newer paper density is used only under its explicitly named mass premise.
-/

set_option autoImplicit false
noncomputable section

namespace GoldbachChowla.RemainderClosure

/-- Rational upper price recorded for the same six actual paid terms.
Its validity as a price is an explicit `ScaledUpperAt` hypothesis below. -/
def paidPriceUpper : ℝ := 5421415744659378883 / 43312326750000000000

/-- The newer paper coefficient, not an unconditional theorem of this module. -/
def paperMassDensity : ℝ :=
  2525476736942864594536223472245706227658319768141223470820071 /
  10472365722628063936316275515825590730134687643000000000000000

def fivePartnerPrice : ℝ := 8 / 1000

def sixSmallPartnerPrice : ℝ := 107 / 2000

def augmentedPaid (paid f5 f6 : ℕ → ℝ) : ℕ → ℝ :=
  fun N => paid N + f5 N + f6 N

def augmentedPaidPrice : ℝ := paidPriceUpper + fivePartnerPrice + sixSmallPartnerPrice

theorem lean_margin_1113 : paidPriceUpper + (1113 / 10000 : ℝ) < leanMassDensity := by
  norm_num [paidPriceUpper, leanMassDensity]

theorem paper_margin_1159 : paidPriceUpper + (1159 / 10000 : ℝ) < paperMassDensity := by
  norm_num [paidPriceUpper, paperMassDensity]

theorem lean_remaining_after_five_six :
    (1113 / 10000 : ℝ) - fivePartnerPrice - sixSmallPartnerPrice = 498 / 10000 := by
  norm_num [fivePartnerPrice, sixSmallPartnerPrice]

theorem paper_remaining_after_five_six :
    (1159 / 10000 : ℝ) - fivePartnerPrice - sixSmallPartnerPrice = 544 / 10000 := by
  norm_num [fivePartnerPrice, sixSmallPartnerPrice]

theorem lean_margin_0498 : augmentedPaidPrice + (498 / 10000 : ℝ) < leanMassDensity := by
  norm_num [augmentedPaidPrice, paidPriceUpper, fivePartnerPrice,
    sixSmallPartnerPrice, leanMassDensity]

theorem paper_margin_0544 : augmentedPaidPrice + (544 / 10000 : ℝ) < paperMassDensity := by
  norm_num [augmentedPaidPrice, paidPriceUpper, fivePartnerPrice,
    sixSmallPartnerPrice, paperMassDensity]

/-- The stronger Lean-proved arithmetic mass is supplied internally. The
six-term price and the displayed actual remainder estimate are not proved here. -/
theorem goldbach_of_1113_residual (s : Shell) :
    ∃ c0 : ℕ, ∀ p : FixedParameters, c0 ≤ p.cutoffPow →
      ∀ paid : ℕ → ℝ,
        ScaledUpperAt s paid paidPriceUpper →
        EventuallyEven (fun N => actualResidual s p paid N ≤
          (1113 / 10000 : ℝ) * mainScale s N / Real.log N) →
        EventuallyEven (fun N => 0 < primePairMass s N ∧ Represents N) := by
  obtain ⟨c0, hclose⟩ := goldbach_of_lean_mass_native_residual_upper s
  refine ⟨c0, ?_⟩
  intro p hp paid hpaid hres
  exact EventuallyEven.mono
    (hclose p hp paid paidPriceUpper (1113 / 10000) hpaid hres lean_margin_1113)
    (fun N hN => hN.2)

/-- The newer paper mass is deliberately an explicit premise. Neither this
mass bound nor the paid/remainder analytic estimates are asserted proved. -/
theorem goldbach_of_1159_residual (s : Shell)
    (hmass : ActualMassLowerAt s paperMassDensity) :
    ∃ c0 : ℕ, ∀ p : FixedParameters, c0 ≤ p.cutoffPow →
      ∀ paid : ℕ → ℝ,
        ScaledUpperAt s paid paidPriceUpper →
        EventuallyEven (fun N => actualResidual s p paid N ≤
          (1159 / 10000 : ℝ) * mainScale s N / Real.log N) →
        EventuallyEven (fun N => 0 < primePairMass s N ∧ Represents N) := by
  obtain ⟨c0, hclose⟩ := goldbach_of_native_residual_upper s paperMassDensity hmass
  refine ⟨c0, ?_⟩
  intro p hp paid hpaid hres
  exact EventuallyEven.mono
    (hclose p hp paid paidPriceUpper (1159 / 10000) hpaid hres paper_margin_1159)
    (fun N hN => hN.2)

theorem augmented_paid_upper (s : Shell) (paid f5 f6 : ℕ → ℝ)
    (hpaid : ScaledUpperAt s paid paidPriceUpper)
    (h5 : ScaledUpperAt s f5 fivePartnerPrice)
    (h6 : ScaledUpperAt s f6 sixSmallPartnerPrice) :
    ScaledUpperAt s (augmentedPaid paid f5 f6) augmentedPaidPrice := by
  exact (hpaid.add h5).add h6

/-- The residual here subtracts all three actual paid functions. Each new
cost estimate remains an input, and its price reduces the residual allowance. -/
theorem goldbach_of_0498_augmented_residual (s : Shell) :
    ∃ c0 : ℕ, ∀ p : FixedParameters, c0 ≤ p.cutoffPow →
      ∀ paid f5 f6 : ℕ → ℝ,
        ScaledUpperAt s paid paidPriceUpper →
        ScaledUpperAt s f5 fivePartnerPrice →
        ScaledUpperAt s f6 sixSmallPartnerPrice →
        EventuallyEven (fun N => actualResidual s p (augmentedPaid paid f5 f6) N ≤
          (498 / 10000 : ℝ) * mainScale s N / Real.log N) →
        EventuallyEven (fun N => 0 < primePairMass s N ∧ Represents N) := by
  obtain ⟨c0, hclose⟩ := goldbach_of_lean_mass_native_residual_upper s
  refine ⟨c0, ?_⟩
  intro p hp paid f5 f6 hpaid h5 h6 hres
  exact EventuallyEven.mono
    (hclose p hp (augmentedPaid paid f5 f6) augmentedPaidPrice (498 / 10000)
      (augmented_paid_upper s paid f5 f6 hpaid h5 h6) hres lean_margin_0498)
    (fun N hN => hN.2)

/-- The .0544 version additionally requires the newer paper mass as a premise. -/
theorem goldbach_of_0544_augmented_residual (s : Shell)
    (hmass : ActualMassLowerAt s paperMassDensity) :
    ∃ c0 : ℕ, ∀ p : FixedParameters, c0 ≤ p.cutoffPow →
      ∀ paid f5 f6 : ℕ → ℝ,
        ScaledUpperAt s paid paidPriceUpper →
        ScaledUpperAt s f5 fivePartnerPrice →
        ScaledUpperAt s f6 sixSmallPartnerPrice →
        EventuallyEven (fun N => actualResidual s p (augmentedPaid paid f5 f6) N ≤
          (544 / 10000 : ℝ) * mainScale s N / Real.log N) →
        EventuallyEven (fun N => 0 < primePairMass s N ∧ Represents N) := by
  obtain ⟨c0, hclose⟩ := goldbach_of_native_residual_upper s paperMassDensity hmass
  refine ⟨c0, ?_⟩
  intro p hp paid f5 f6 hpaid h5 h6 hres
  exact EventuallyEven.mono
    (hclose p hp (augmentedPaid paid f5 f6) augmentedPaidPrice (544 / 10000)
      (augmented_paid_upper s paid f5 f6 hpaid h5 h6) hres paper_margin_0544)
    (fun N hN => hN.2)

end GoldbachChowla.RemainderClosure