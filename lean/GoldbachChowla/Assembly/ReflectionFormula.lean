import GoldbachChowla.Assembly.ActualObjects

/-! An explicit affine-reflection formula for the actual complete core.
Every positive unit modulus below the cutoff and the actual common center
are retained. No estimate or equivalence with an uncentered hypothesis is
asserted here. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

def actualReflectionSum (s : Shell) (p : FixedParameters) (N : ℕ) : ℝ :=
  ∑ k ∈ unitModuli (cutoff p.cutoffPow N) N, muR k ^ 2 * Real.log k *
    ∑ y ∈ ((Finset.Ico 1 N).filter (fun y => k*y < N)).filter
      (fun y => k.Coprime y), muR y * actualSource s N (N-k*y)

theorem actualReflectionSum_eq_rawSmall (s : Shell) (p : FixedParameters) (N : ℕ) :
    actualReflectionSum s p N = rawSmall (actualSource s) (cutoff p.cutoffPow N) N := by
  exact (rawSmall_reflection (actualSource s) (cutoff p.cutoffPow N) N).symm

theorem actualCore_eq_reflectionSum (s : Shell) (p : FixedParameters) (N : ℕ) :
    actualCore s p N = -actualReflectionSum s p N / Real.log N +
      ((singularSeries N + centerCoefficient (cutoff p.cutoffPow N) N) *
        center (actualSource s) N) / Real.log N := by
  rw [actualReflectionSum_eq_rawSmall]
  exact completeCore_raw (actualSource s) (cutoff p.cutoffPow) singularSeries N

end GoldbachChowla
