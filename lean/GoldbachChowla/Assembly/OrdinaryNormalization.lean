import GoldbachChowla.Assembly.ActualObjects
import GoldbachChowla.Analytic.WheelBVNormalization

/-! Discharge the already proved wheel normalization in the actual
arithmetic assembly.  The ordinary ledger lower bound is still an explicit
unproved input; the open reflected-core budget is unchanged. -/
set_option autoImplicit false
noncomputable section

namespace GoldbachChowla

def actualOrdinaryBounds_of_ledger_lower (s : Shell) (p : FixedParameters)
    (hledger : EventuallyEven (fun N =>
      -(1/10000)*mainScale s N ≤ actualLedgerError s p N)) : ActualOrdinaryBounds s p where
  estimates := by
    have hpos : 0 < p.wheelPow := by have := p.wheel_gt_two; omega
    have hnorm := eventuallyEven_wheelBudget_normalization_upper s p.wheelPow hpos
    exact EventuallyEven.and hnorm hledger

theorem actual_reduction_of_ledger_lower (s : Shell) (p : FixedParameters)
    (hledger : EventuallyEven (fun N =>
      -(1/10000)*mainScale s N ≤ actualLedgerError s p N))
    (hcore : ActualCoreBudget s p) :
    EventuallyEven (fun N => (1/5 : ℝ)*mainScale s N ≤ primePairMass s N ∧
      0 < primePairMass s N ∧ Represents N) :=
  actual_reduction_of_ordinary_bounds s p
    (actualOrdinaryBounds_of_ledger_lower s p hledger) hcore

end GoldbachChowla
