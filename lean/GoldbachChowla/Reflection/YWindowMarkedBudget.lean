import GoldbachChowla.Reflection.YWindowClosure

/-! Budget assembly for the refined marked Y-window estimates.

The nine actual price inequalities and the three short-centre inequalities
are explicit hypotheses. This file proves their finite and eventual assembly
for the original charge. The coefficient unit is microScale U = U / 10^6.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla.YWindow

def microScale (U : ℝ) : ℝ := U / 10^6

inductive MarkedPaidBlock
  | c001 | highRanks | balancedMiddle | balancedUpper | retainedFourPrime
  | fourMarkers | threeOther | shortCofactor | threeMiddle
  deriving DecidableEq

instance : Fintype MarkedPaidBlock where
  elems := {.c001, .highRanks, .balancedMiddle, .balancedUpper, .retainedFourPrime,
    .fourMarkers, .threeOther, .shortCofactor, .threeMiddle}
  complete b := by cases b <;> simp

def markedPrice : MarkedPaidBlock → ℝ
  | .c001 => 13 / 1000
  | .highRanks => 135 / 1000
  | .balancedMiddle => 372 / 1000
  | .balancedUpper => 455 / 1000
  | .retainedFourPrime => 79 / 1000
  | .fourMarkers => 152 / 1000
  | .threeOther => 357 / 1000
  | .shortCofactor => 13 / 10000
  | .threeMiddle => 561 / 1000

def markedRemainderPrice : ℝ := 2861 / 10000
def compactZeroPrice : ℝ := 66 / 1000
def compactOnePrice : ℝ := 212 / 1000
def compactTwoPrice : ℝ := 163 / 1000

theorem marked_price_sum :
    (∑ b : MarkedPaidBlock, markedPrice b) = 21253 / 10000 := by
  norm_num [Finset.univ, Fintype.elems, markedPrice]

/-- Finite assembly preserves the sign of every supplied actual block. -/
theorem marked_paid_sum_le (V : ℝ) (piece : MarkedPaidBlock → ℝ)
    (hp : ∀ b, piece b ≤ markedPrice b * V) :
    (∑ b, piece b) ≤ (21253 / 10000 : ℝ) * V := by
  calc
    (∑ b, piece b) ≤ ∑ b, markedPrice b * V :=
      Finset.sum_le_sum fun b _ => hp b
    _ = (21253 / 10000 : ℝ) * V := by
      rw [← Finset.sum_mul, marked_price_sum]

/-- The recorded improvements apply to the same unpaid signed sum. -/
theorem marked_budget_refinement :
    (1657 / 10000 : ℝ) +
        ((204 / 10000 - 13 / 1000) + (217 / 1000 - 135 / 1000) +
         (516 / 1000 - 372 / 1000) + (600 / 1000 - 455 / 1000)) +
        (169 / 1000 - 79 / 1000) +
        (214 / 1000 - 152 / 1000) + (508 / 1000 - 357 / 1000)
      = 8471 / 10000 := by norm_num

theorem marked_middle_payment :
    (8471 / 10000 : ℝ) - markedPrice .threeMiddle = markedRemainderPrice := by
  norm_num [markedPrice, markedRemainderPrice]

theorem marked_compact_payments :
    markedRemainderPrice - compactZeroPrice - compactTwoPrice = (571 / 10000 : ℝ) ∧
    markedRemainderPrice - compactZeroPrice - compactOnePrice - compactTwoPrice =
      (-1549 / 10000 : ℝ) := by
  norm_num [markedRemainderPrice, compactZeroPrice, compactOnePrice, compactTwoPrice]

/-- Short centres, nine prices and the open remainder give the interior
target with strict margin .000534 in V units. -/
theorem marked_interior_upper
    (V shortCentre boxCentre negativeShort remainder : ℝ)
    (piece : MarkedPaidBlock → ℝ)
    (hshort : shortCentre ≤ 1438901 / 1000000 * V)
    (hbox : 85485 / 1000000 * V ≤ boxCentre)
    (hnegative : 1709865 / 1000000 * V ≤ negativeShort)
    (hp : ∀ b, piece b ≤ markedPrice b * V)
    (hrem : remainder ≤ markedRemainderPrice * V) :
    shortCentre - 2 * boxCentre - negativeShort + (∑ b, piece b) + remainder ≤
      (1969466 / 1000000 : ℝ) * V := by
  have hpaid := marked_paid_sum_le V piece hp
  unfold markedRemainderPrice at hrem
  linarith only [hshort, hbox, hnegative, hpaid, hrem]

theorem marked_interior_strict_margin :
    (197 / 100 : ℝ) - 1969466 / 1000000 = 534 / 1000000 := by norm_num

/-- Pointwise link to the actual Y charge after supplying an exact partition.
shortCentre represents S_X, boxCentre M_B and negativeShort C_short.
Every reflected price and the remaining one-sided bound is an input. -/
theorem y_credit_of_marked_prices
    (U reference charge edge shortCentre boxCentre negativeShort remainder : ℝ)
    (piece : MarkedPaidBlock → ℝ)
    (hU : 0 ≤ U)
    (hidentity : charge = -reference + edge +
      (shortCentre - 2 * boxCentre - negativeShort + (∑ b, piece b) + remainder))
    (href : 370 / 100000000 * U ≤ reference)
    (hedge : edge ≤ 2 / 100000000 * U)
    (hshort : shortCentre ≤ 1438901 / 1000000 * microScale U)
    (hbox : 85485 / 1000000 * microScale U ≤ boxCentre)
    (hnegative : 1709865 / 1000000 * microScale U ≤ negativeShort)
    (hp : ∀ b, piece b ≤ markedPrice b * microScale U)
    (hrem : remainder ≤ markedRemainderPrice * microScale U) :
    charge ≤ -yCredit * U := by
  have hi := marked_interior_upper (microScale U) _ _ _ _ piece
    hshort hbox hnegative hp hrem
  dsimp [microScale] at hi
  unfold yCredit
  linarith only [hi, hidentity, href, hedge, hU]

/-- All three compact bands can enter the remainder if everything else
supplies the stated negative one-sided bound. -/
theorem marked_remainder_of_compact_bounds
    (V zero one two other : ℝ)
    (hzero : zero ≤ compactZeroPrice * V)
    (hone : one ≤ compactOnePrice * V)
    (htwo : two ≤ compactTwoPrice * V)
    (hother : other ≤ (-1549 / 10000 : ℝ) * V) :
    zero + one + two + other ≤ markedRemainderPrice * V := by
  unfold compactZeroPrice compactOnePrice compactTwoPrice markedRemainderPrice at *
  linarith only [hzero, hone, htwo, hother]

/-- Same-parameter eventual interface for the existing charge and nativeScale.
All open analytic inputs remain quantified premises. -/
theorem eventual_y_credit_of_marked_prices
    (s : Shell)
    (reference edge shortCentre boxCentre negativeShort remainder : ℕ → ℝ)
    (piece : ℕ → MarkedPaidBlock → ℝ)
    (hidentity : EventuallyEven fun N => charge s N = -reference N + edge N +
      (shortCentre N - 2 * boxCentre N - negativeShort N +
        (∑ b, piece N b) + remainder N))
    (href : EventuallyEven fun N => 370 / 100000000 * nativeScale s N ≤ reference N)
    (hedge : EventuallyEven fun N => edge N ≤ 2 / 100000000 * nativeScale s N)
    (hshort : EventuallyEven fun N =>
      shortCentre N ≤ 1438901 / 1000000 * microScale (nativeScale s N))
    (hbox : EventuallyEven fun N =>
      85485 / 1000000 * microScale (nativeScale s N) ≤ boxCentre N)
    (hnegative : EventuallyEven fun N =>
      1709865 / 1000000 * microScale (nativeScale s N) ≤ negativeShort N)
    (hp : EventuallyEven fun N =>
      ∀ b, piece N b ≤ markedPrice b * microScale (nativeScale s N))
    (hrem : EventuallyEven fun N =>
      remainder N ≤ markedRemainderPrice * microScale (nativeScale s N)) :
    EventuallyEven fun N => charge s N ≤ -yCredit * nativeScale s N := by
  apply EventuallyEven.mono ((eventuallyEven_ge 2).and
    (hidentity.and (href.and (hedge.and (hshort.and (hbox.and
      (hnegative.and (hp.and hrem))))))))
  intro N hN
  obtain ⟨hN2, hid, hr, he, hs, hb, hn, hpN, hm⟩ := hN
  have hscale : 0 ≤ nativeScale s N :=
    div_nonneg (mainScale_pos s (by omega)).le (Real.log_natCast_nonneg N)
  exact y_credit_of_marked_prices _ _ _ _ _ _ _ _ (piece N) hscale
    hid hr he hs hb hn hpN hm

end GoldbachChowla.YWindow
