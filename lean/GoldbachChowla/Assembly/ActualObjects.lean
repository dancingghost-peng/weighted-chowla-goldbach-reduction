import GoldbachChowla.Basic.Parameters
import GoldbachChowla.Source.SmallFactorCancellation
import GoldbachChowla.Weight.PolyhedralDomainMeasurable
import GoldbachChowla.Assembly.EventualClosure
import GoldbachChowla.Analytic.ElementaryAsymptotics
import GoldbachChowla.Analytic.SingularSeriesPositive
import GoldbachChowla.Certificate.DensityComplete

/-! Actual arithmetic specialization. The only conditional terminal in this
file explicitly retains actual ordinary proof obligations. It is not the
fully instantiated main theorem of the manuscript. -/
set_option autoImplicit false
noncomputable section

namespace GoldbachChowla

def actualCore (s : Shell) (p : FixedParameters) (N : ℕ) : ℝ :=
  completeCore (actualSource s) (cutoff p.cutoffPow) singularSeries N

def actualBudget (s : Shell) (p : FixedParameters) (N : ℕ) : ℝ :=
  wheelBudget s p.wheelPow N

def ActualCoreBudget (s : Shell) (p : FixedParameters) : Prop :=
  EventuallyEven (fun N => actualCore s p N ≤ actualBudget s p N / 30)

def ActualAbsoluteCoreBudget (s : Shell) (p : FixedParameters) : Prop :=
  EventuallyEven (fun N => |actualCore s p N| ≤ actualBudget s p N / 30)

theorem actualBudget_nonneg (s : Shell) (p : FixedParameters) (N : ℕ) :
    0 ≤ actualBudget s p N := wheelBudget_nonneg s p.wheelPow N

theorem actual_absolute_budget_implies_upper (s : Shell) (p : FixedParameters)
    (h : ActualAbsoluteCoreBudget s p) : ActualCoreBudget s p := by
  exact EventuallyEven.mono h (fun N hN => (le_abs_self _).trans hN)

theorem actual_strict_budget_implies_upper (s : Shell) (p : FixedParameters)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (h : EventuallyEven (fun N =>
      actualCore s p N ≤ (1/30-δ)*actualBudget s p N)) : ActualCoreBudget s p := by
  apply EventuallyEven.mono h
  intro N hN
  have hc : (1/30 : ℝ)-δ ≤ 1/30 := sub_le_self _ hδ
  have ht := hN.trans (mul_le_mul_of_nonneg_right hc (actualBudget_nonneg s p N))
  simpa [div_eq_mul_inv, mul_comm] using ht

def actualLedgerError (s : Shell) (p : FixedParameters) (N : ℕ) : ℝ :=
  ordinaryLedgerError (actualSource s) (cutoff p.cutoffPow)
    singularSeries (shellLength s) actualDensity N

theorem actual_finite_ledger (s : Shell) (p : FixedParameters) (N : ℕ)
    (hN : 3 ≤ N) (hK : cutoff p.cutoffPow N ≤ N) :
    evalFPrimePair (actualSource s) N = actualDensity * mainScale s N -
      Real.log N * actualCore s p N + actualLedgerError s p N := by
  have hn : (1 : ℝ) < N := by
    exact_mod_cast (show 1 < N by omega)
  have hlog : Real.log (N : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hn)
  exact finite_ledger_with_error (actualSource s) (actualSource_unitSupport s)
    (cutoff p.cutoffPow) singularSeries (shellLength s) actualDensity N hK hlog

/-- This is a checklist of uninstantiated actual mathematical obligations.
No global analytic axiom is declared and no field is claimed proved. -/
structure ActualOrdinaryBounds (s : Shell) (p : FixedParameters) where
  estimates : EventuallyEven (fun N =>
    Real.log N * actualBudget s p N ≤ (1+1/10000) * mainScale s N ∧
    -(1/10000) * mainScale s N ≤ actualLedgerError s p N)

/-- The finite ledger is supplied by a proved theorem rather than an
arbitrary caller-provided equality or arbitrary residual. -/
def actualOrdinaryInputs (s : Shell) (p : FixedParameters)
    (bounds : ActualOrdinaryBounds s p) :
    OrdinaryClosureInputs (actualSource s) (cutoff p.cutoffPow)
      singularSeries (actualBudget s p) s where
  density := actualDensity
  density_lower := actual_density_lower
  error := actualLedgerError s p
  estimates := by
    apply EventuallyEven.mono
      (EventuallyEven.and bounds.estimates
        (EventuallyEven.and (eventuallyEven_cutoff_preconditions p.cutoffPow)
          (eventuallyEven_mainScale_pos s)))
    intro N h
    obtain ⟨⟨hnorm, herr⟩, ⟨hN, _, _, hK⟩, hP⟩ := h
    exact ⟨hP, actual_finite_ledger s p N hN hK,
      actualSource_primePair_le s N, hnorm, herr⟩

/-- Actual source, actual integral, actual cutoff, actual Euler product and
actual wheel budget are fixed. The ordinary bounds remain explicit inputs. -/
theorem actual_reduction_of_ordinary_bounds (s : Shell) (p : FixedParameters)
    (bounds : ActualOrdinaryBounds s p) (hcore : ActualCoreBudget s p) :
    EventuallyEven (fun N =>
      (1/5 : ℝ) * mainScale s N ≤ primePairMass s N ∧
      0 < primePairMass s N ∧ Represents N) := by
  have hc : CoreUpperEventually (actualSource s) (cutoff p.cutoffPow)
      singularSeries (actualBudget s p) := by
    apply EventuallyEven.mono hcore
    intro N hN
    simpa [actualCore, div_eq_mul_inv, mul_comm] using hN
  exact core_upper_implies_eventual_prime_pairs (actualSource s)
    (cutoff p.cutoffPow) singularSeries (actualBudget s p) s
    (actualOrdinaryInputs s p bounds) hc

theorem actual_absolute_reduction_of_ordinary_bounds (s : Shell) (p : FixedParameters)
    (bounds : ActualOrdinaryBounds s p) (hcore : ActualAbsoluteCoreBudget s p) :
    EventuallyEven (fun N =>
      (1/5 : ℝ) * mainScale s N ≤ primePairMass s N ∧
      0 < primePairMass s N ∧ Represents N) :=
  actual_reduction_of_ordinary_bounds s p bounds
    (actual_absolute_budget_implies_upper s p hcore)

end GoldbachChowla
