import GoldbachChowla.Analytic.DirichletPartialConvolution
import GoldbachChowla.Analytic.MoebiusLogCancellationReal

/-! Exact convolution formulas at literal real cutoffs for the actual
N-coprime mu/phi partial sums. -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped BigOperators

namespace GoldbachChowla

def gyMassPartialReal (x : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, gyDirichletCoeff N n

def gyLogPartialReal (x : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, gyDirichletCoeff N n*Real.log (x/(n : ℝ))

def gyMuMassBaselineReal (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ)/(n : ℝ)

def gyMuLogBaselineReal (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    ((ArithmeticFunction.moebius n : ℝ)/(n : ℝ))*Real.log (x/(n : ℝ))

@[simp] theorem gyMassPartialReal_natCast (x N : ℕ) : gyMassPartialReal (x : ℝ) N = gyMassPartial x N := by
  simp only [gyMassPartialReal,Nat.floor_natCast,gyMassPartial_eq_coefficient_sum]

@[simp] theorem gyLogPartialReal_natCast (x N : ℕ) : gyLogPartialReal (x : ℝ) N = gyLogPartial x N := by
  simp only [gyLogPartialReal,Nat.floor_natCast,gyLogPartial_eq_coefficient_sum]

theorem gyMassPartialReal_convolution (N : ℕ) {x : ℝ} (hx : 0 < x) :
    gyMassPartialReal x N = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
      gyConvolutionKernel N d*gyMuMassBaselineReal (x/(d : ℝ)) := by
  have hc : gyDirichletCoeff N = gyConvolutionKernel N*
      dirichletDivideNat (ArithmeticFunction.moebius : ArithmeticFunction ℝ) := by
    rw [gyDirichletCoeff_convolution,mul_comm]
  have h := dirichlet_partial_convolution (gyConvolutionKernel N)
    (dirichletDivideNat (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) (fun _ => 1) hx
  simpa only [gyMassPartialReal,gyMuMassBaselineReal,hc,mul_one,dirichletDivideNat_apply,
    ArithmeticFunction.intCoe_apply] using h

theorem gyLogPartialReal_convolution (N : ℕ) {x : ℝ} (hx : 0 < x) :
    gyLogPartialReal x N = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
      gyConvolutionKernel N d*gyMuLogBaselineReal (x/(d : ℝ)) := by
  have hc : gyDirichletCoeff N = gyConvolutionKernel N*
      dirichletDivideNat (ArithmeticFunction.moebius : ArithmeticFunction ℝ) := by
    rw [gyDirichletCoeff_convolution,mul_comm]
  have h := dirichlet_partial_convolution (gyConvolutionKernel N)
    (dirichletDivideNat (ArithmeticFunction.moebius : ArithmeticFunction ℝ))
    (fun n => Real.log (x/(n : ℝ))) hx
  simpa only [gyLogPartialReal,gyMuLogBaselineReal,hc,dirichletDivideNat_apply,
    ArithmeticFunction.intCoe_apply,Nat.cast_mul,div_div] using h

theorem gyMuBaselines_log_precision (P : ℝ) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      |gyMuMassBaselineReal x| ≤ C/(Real.log x)^P ∧
      |gyMuLogBaselineReal x-1| ≤ C/(Real.log x)^P :=
  moebius_reciprocal_and_log_weighted_log_precision_real P

end GoldbachChowla
