import GoldbachChowla.Reflection.YWindowQuadrature

/-! Rational replay of the partner-kernel integration calculator.
The finite arithmetic below uses the same nine-term logarithm interval as
the Python checker. Its identification with real logarithms and integration
is a separate hypothesis of the analytic application.
-/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GoldbachChowla.YWindow

def markedLogLower (x : ℚ) : ℚ :=
  let t := (x-1)/(x+1)
  2 * ((List.range 9).map fun i => t^(2*i+1) / ((2*i+1 : ℕ) : ℚ)).sum

def markedLogUpper (x : ℚ) : ℚ :=
  let t := (x-1)/(x+1)
  markedLogLower x + 2*t^19/(19*(1-t*t))

def markedCoordinateLower : Fin 4 → ℚ := ![101/1000,107/1000,116/1000,177/1000]
def markedCoordinateUpper : Fin 4 → ℚ := ![106/1000,113/1000,121/1000,184/1000]

def markedAxisLogLower (i : Fin 4) : ℚ :=
  markedLogLower (markedCoordinateUpper i / markedCoordinateLower i)
def markedAxisLogUpper (i : Fin 4) : ℚ :=
  markedLogUpper (markedCoordinateUpper i / markedCoordinateLower i)
def markedAxisComplementLower (i : Fin 4) : ℚ :=
  markedLogLower ((1-markedCoordinateLower i)/(1-markedCoordinateUpper i))
def markedAxisComplementUpper (i : Fin 4) : ℚ :=
  markedLogUpper ((1-markedCoordinateLower i)/(1-markedCoordinateUpper i))

def markedKernelIntegralLower : ℚ :=
  2 * (∏ i, markedAxisLogLower i) -
    ∑ i : Fin 4, ∑ j : Fin 4,
      if i = j then 0 else markedAxisComplementUpper i *
        (markedCoordinateUpper j-markedCoordinateLower j) *
        ∏ k : Fin 4, if k = i ∨ k = j then 1 else markedAxisLogUpper k

def markedKernelIntegralUpper : ℚ :=
  2 * (∏ i, markedAxisLogUpper i) -
    ∑ i : Fin 4, ∑ j : Fin 4,
      if i = j then 0 else markedAxisComplementLower i *
        (markedCoordinateUpper j-markedCoordinateLower j) *
        ∏ k : Fin 4, if k = i ∨ k = j then 1 else markedAxisLogLower k

def markedWorstKernelEnvelope : ℚ := (499/1000) * (157266201 / 10^13)

/-- Kernel-checked rational arithmetic for the exact-kernel improvement.
No floating-point calculation or native decision procedure is used. -/
theorem marked_kernel_ratio_arithmetic :
    (97707 / 100000 : ℚ) <
        markedKernelIntegralLower / markedWorstKernelEnvelope ∧
      markedKernelIntegralUpper / markedWorstKernelEnvelope < (97708 / 100000 : ℚ) := by
  decide +kernel

theorem marked_kernel_interval_order :
    0 < markedKernelIntegralLower ∧
      markedKernelIntegralLower ≤ markedKernelIntegralUpper := by
  decide +kernel

end GoldbachChowla.YWindow
