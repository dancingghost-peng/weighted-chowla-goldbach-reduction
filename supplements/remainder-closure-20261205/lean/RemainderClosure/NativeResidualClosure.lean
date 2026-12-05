import GoldbachChowla.Assembly.WeightedReflectionReduction
import Mathlib.Tactic

/-!
# Native-scale conditional remainder closure

The ordinary source BV, complementary tail and reflected-center correction are
proved inputs from the unchanged base library. The arithmetic mass coefficient
is a parameter. The paid sum and its remainder are literal functions, and their
upper bounds remain explicit hypotheses. No reflected-core estimate is proved.
-/

set_option autoImplicit false
noncomputable section
open Filter

namespace GoldbachChowla.RemainderClosure

/-- A one-sided lower bound for the mass of the unchanged actual source. -/
def ActualMassLowerAt (s : Shell) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → EventuallyEven (fun N =>
    (c - ε) * shellLength s N ≤ plainMass (actualSource s) N)

/-- Epsilon-form upper limsup on the native scale. This formulation needs no
extra boundedness assumptions about `Filter.limsup` in the conditional order ℝ. -/
def ScaledUpperAt (s : Shell) (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → EventuallyEven (fun N =>
    Real.log N * f N ≤ (a + ε) * mainScale s N)

/-- The exact remaining core after subtracting a specified actual paid sum. -/
def actualResidual (s : Shell) (p : FixedParameters) (paid : ℕ → ℝ) (N : ℕ) : ℝ :=
  actualCore s p N - paid N

theorem actualCore_eq_residual_add_paid (s : Shell) (p : FixedParameters)
    (paid : ℕ → ℝ) (N : ℕ) :
    actualCore s p N = actualResidual s p paid N + paid N := by
  unfold actualResidual
  ring

theorem ScaledUpperAt.add {s : Shell} {f g : ℕ → ℝ} {a b : ℝ}
    (hf : ScaledUpperAt s f a) (hg : ScaledUpperAt s g b) :
    ScaledUpperAt s (fun N => f N + g N) (a + b) := by
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  apply EventuallyEven.mono (EventuallyEven.and (hf (ε / 2) hhalf) (hg (ε / 2) hhalf))
  intro N hN
  dsimp only
  nlinarith only [hN.1, hN.2]

/-- Convert the displayed native quotient bound into the multiplication form
used by the ledger. Only the eventual positive logarithm is required. -/
theorem scaled_upper_of_native_upper (s : Shell) (f : ℕ → ℝ) (r : ℝ)
    (h : EventuallyEven (fun N => f N ≤ r * mainScale s N / Real.log N)) :
    EventuallyEven (fun N => Real.log N * f N ≤ r * mainScale s N) := by
  apply EventuallyEven.mono (EventuallyEven.and h (eventuallyEven_ge 3))
  intro N hN
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  simpa only [mul_comm (Real.log (N : ℝ)) (f N)] using (le_div_iff₀ hL).mp hN.1

/-- The base arithmetic mass theorem supplies the conservative coefficient. -/
theorem actual_certified_mass_lower (s : Shell) :
    ActualMassLowerAt s certifiedDensity :=
  actualCertifiedMassLower_unconditional s

/-- At every sufficiently large fixed cutoff, ordinary analysis gives an
arbitrarily small ledger loss. The cutoff is chosen before the error precision,
and no wheel lower normalization or reflected budget is an input. -/
theorem native_ledger_lower_of_mass (s : Shell) :
    ∃ c0 : ℕ, ∀ p : FixedParameters, c0 ≤ p.cutoffPow →
      ∀ c : ℝ, ActualMassLowerAt s c → ∀ ε : ℝ, 0 < ε →
        EventuallyEven (fun N =>
          (c - ε) * mainScale s N - Real.log N * actualCore s p N ≤
            evalFPrimePair (actualSource s) N) := by
  obtain ⟨c0, htail⟩ := actualSource_largeTail_log_precision_of_fullPrefixBV s
    (actualFullPrefixBV_unconditional s) 1
  refine ⟨c0, ?_⟩
  intro p hp c hmass ε hε
  let η : ℝ := ε / 3
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨C, hC, htailp⟩ := htail p.cutoffPow hp
  have hsmall := eventually_N_div_log_le_mainScale s C η hC.le hη
  have htailEven : EventuallyEven (fun N =>
      |largeTail (actualSource s) (cutoff p.cutoffPow N) N -
        singularSeries N * plainMass (actualSource s) N| ≤ η * mainScale s N) := by
    obtain ⟨N0, hall⟩ := eventually_atTop.mp (htailp.and hsmall)
    refine ⟨N0, ?_⟩
    intro N hN heven
    obtain ⟨ht, hs⟩ := hall N hN
    have htN := ht heven
    rw [Real.rpow_one] at htN
    exact htN.trans hs
  have hcenter := actual_centerCorrection_eventually_small s p.cutoffPow η hη
  obtain ⟨N0, hall⟩ := EventuallyEven.and htailEven
    (EventuallyEven.and (hmass η hη)
      (EventuallyEven.and hcenter (eventuallyEven_cutoff_preconditions p.cutoffPow)))
  refine ⟨N0, ?_⟩
  intro N hN heven
  obtain ⟨ht, hm, hc, _hN3, hlog, _hK1, hK⟩ := hall N hN heven
  have hledger : evalFPrimePair (actualSource s) N =
      largeTail (actualSource s) (cutoff p.cutoffPow N) N -
        Real.log N * actualCore s p N +
        (singularSeries N + centerCoefficient (cutoff p.cutoffPow N) N) *
          center (actualSource s) N := by
    simpa only [actualCore] using finite_ledger (actualSource s) (actualSource_unitSupport s)
      (cutoff p.cutoffPow) singularSeries N hK hlog
  have htLower := (neg_le_abs _).trans ht
  have hcLower := (neg_le_abs _).trans hc
  have hmScale := mul_le_mul_of_nonneg_left hm (singularSeries_pos N).le
  unfold mainScale at *
  dsimp [η] at *
  nlinarith only [hledger, htLower, hcLower, hmScale]

/-- Conditional Goldbach reduction on the native scale. Both the paid estimate
and the exact remaining-core upper bound are hypotheses; the ordinary analysis
is instantiated internally. The output is quantitative, but only eventual. -/
theorem goldbach_of_native_residual_budget (s : Shell) (c : ℝ)
    (hmass : ActualMassLowerAt s c) :
    ∃ c0 : ℕ, ∀ p : FixedParameters, c0 ≤ p.cutoffPow →
      ∀ (paid : ℕ → ℝ) (a r : ℝ),
        ScaledUpperAt s paid a →
        EventuallyEven (fun N =>
          Real.log N * actualResidual s p paid N ≤ r * mainScale s N) →
        a + r < c →
        EventuallyEven (fun N =>
          ((c - a - r) / 2) * mainScale s N ≤ primePairMass s N ∧
          0 < primePairMass s N ∧ Represents N) := by
  obtain ⟨c0, hledger⟩ := native_ledger_lower_of_mass s
  refine ⟨c0, ?_⟩
  intro p hp paid a r hpaid hres hgap
  let ε : ℝ := (c - a - r) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hledgerp := hledger p hp c hmass ε hε
  obtain ⟨N0, hall⟩ := EventuallyEven.and hledgerp
    (EventuallyEven.and (hpaid ε hε)
      (EventuallyEven.and hres (eventuallyEven_mainScale_pos s)))
  refine ⟨N0, ?_⟩
  intro N hN heven
  obtain ⟨hled, hpay, hrem, hP⟩ := hall N hN heven
  have hminorant := actualSource_primePair_le s N
  have hbound : ((c - a - r) / 2) * mainScale s N ≤ primePairMass s N := by
    unfold actualResidual at hrem
    dsimp [ε] at hled hpay
    nlinarith only [hled, hpay, hrem, hminorant]
  have hcoeff : 0 < (c - a - r) / 2 := by linarith
  have hpos : 0 < primePairMass s N := (mul_pos hcoeff hP).trans_le hbound
  exact ⟨hbound, hpos, represents_of_positive_mass s N hpos⟩

/-- Quotient-form version matching the paper's displayed remainder bound. -/
theorem goldbach_of_native_residual_upper (s : Shell) (c : ℝ)
    (hmass : ActualMassLowerAt s c) :
    ∃ c0 : ℕ, ∀ p : FixedParameters, c0 ≤ p.cutoffPow →
      ∀ (paid : ℕ → ℝ) (a r : ℝ),
        ScaledUpperAt s paid a →
        EventuallyEven (fun N =>
          actualResidual s p paid N ≤ r * mainScale s N / Real.log N) →
        a + r < c →
        EventuallyEven (fun N =>
          ((c - a - r) / 2) * mainScale s N ≤ primePairMass s N ∧
          0 < primePairMass s N ∧ Represents N) := by
  obtain ⟨c0, hclose⟩ := goldbach_of_native_residual_budget s c hmass
  refine ⟨c0, ?_⟩
  intro p hp paid a r hpaid hres hgap
  exact hclose p hp paid a r hpaid
    (scaled_upper_of_native_upper s (actualResidual s p paid) r hres) hgap

end GoldbachChowla.RemainderClosure