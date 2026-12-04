import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

/-! Exact, unreduced rational cell charges for the 64-by-64 certificate.
The four corner terms and the factor 16 are recomputed, not imported as a table. -/
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace GoldbachChowla.PublicSupplement.Fractional

def gridSize : ℕ := 64
def roundingScale : ℕ := 10 ^ 16

def nodeNumerator (i : ℕ) : ℕ := 61440 + 79 * i
def complementNumerator (i j : ℕ) : ℕ := 69120 - 79 * (i + j)
def leftNumerator (i : ℕ) : ℕ := 191 - 3 * i
def rightNumerator (i : ℕ) : ℕ := 190 - 3 * i
def cornerDenominator (i j : ℕ) : ℕ :=
  nodeNumerator i * nodeNumerator j * complementNumerator i j ^ 2

def commonDenominator (i j : ℕ) : ℕ :=
  cornerDenominator i j * cornerDenominator i (j + 1) *
  cornerDenominator (i + 1) j * cornerDenominator (i + 1) (j + 1)

def fourCornerNumerator (i j : ℕ) : ℕ :=
  leftNumerator i * leftNumerator j *
      cornerDenominator i (j + 1) * cornerDenominator (i + 1) j *
      cornerDenominator (i + 1) (j + 1) +
  leftNumerator i * rightNumerator j *
      cornerDenominator i j * cornerDenominator (i + 1) j *
      cornerDenominator (i + 1) (j + 1) +
  rightNumerator i * leftNumerator j *
      cornerDenominator i j * cornerDenominator i (j + 1) *
      cornerDenominator (i + 1) (j + 1) +
  rightNumerator i * rightNumerator j *
      cornerDenominator i j * cornerDenominator i (j + 1) *
      cornerDenominator (i + 1) j

-- 155800324000000/13689 = 16 * (6241/2106000)^2 * 3000^4.
def cellNumerator (i j : ℕ) : ℕ := 155800324000000 * fourCornerNumerator i j
def cellDenominator (i j : ℕ) : ℕ := 13689 * commonDenominator i j
def cellRational (i j : ℕ) : ℚ :=
  (cellNumerator i j : ℚ) / (cellDenominator i j : ℚ)
def cellCharge (i j : ℕ) : ℕ :=
  (roundingScale * cellNumerator i j + cellDenominator i j - 1) /
    cellDenominator i j

def rowCharge (i : ℕ) : ℕ := ((List.range 64).map (cellCharge i)).sum
def totalCharge : ℕ := ((List.range 64).map rowCharge).sum
def certifiedUpper : ℚ := (998957932722265 : ℚ) / 10 ^ 16

theorem scale_factor_exact :
    (155800324000000 : ℚ) / 13689 =
      16 * (6241 / 2106000 : ℚ) ^ 2 * (3000 : ℚ) ^ 4 := by
  norm_num

theorem certifiedUpper_lt : certifiedUpper < (99896 : ℚ) / 10 ^ 6 := by
  norm_num [certifiedUpper]

#print axioms scale_factor_exact
#print axioms certifiedUpper_lt

end GoldbachChowla.PublicSupplement.Fractional
