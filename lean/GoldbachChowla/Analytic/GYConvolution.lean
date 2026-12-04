import GoldbachChowla.Analytic.CenterCoefficient
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-! Actual Dirichlet-convolution coefficients for the N-coprime
Goldston--Yildirim sums. The kernel is defined from the actual mu/phi
coefficients, rather than being an assumed summable correction. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

def dirichletDivideNat (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => f n/(n : ℝ),by simp⟩

@[simp] theorem dirichletDivideNat_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    dirichletDivideNat f n = f n/(n : ℝ) := rfl

theorem dirichletDivideNat_mul (f g : ArithmeticFunction ℝ) :
    dirichletDivideNat (f*g) = dirichletDivideNat f * dirichletDivideNat g := by
  ext n
  simp only [dirichletDivideNat_apply,ArithmeticFunction.mul_apply,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  have hdn : d.1*d.2 = n := (Nat.mem_divisorsAntidiagonal.mp hd).1
  have hc : (d.1 : ℝ)*(d.2 : ℝ) = n := by exact_mod_cast hdn
  rw [← hc]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

@[simp] theorem dirichletDivideNat_one : dirichletDivideNat 1 = 1 := by
  ext n
  by_cases hn : n = 1 <;> simp [dirichletDivideNat_apply,ArithmeticFunction.one_apply,hn]

def gyDirichletCoeff (N : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n.Coprime N then (ArithmeticFunction.moebius n : ℝ)/(Nat.totient n : ℝ) else 0,
    by simp⟩

@[simp] theorem gyDirichletCoeff_apply (N n : ℕ) :
    gyDirichletCoeff N n =
      if n.Coprime N then (ArithmeticFunction.moebius n : ℝ)/(Nat.totient n : ℝ) else 0 := rfl

def gyConvolutionKernel (N : ℕ) : ArithmeticFunction ℝ :=
  gyDirichletCoeff N * dirichletDivideNat (ArithmeticFunction.zeta : ArithmeticFunction ℝ)

theorem moebiusDivNat_mul_reciprocalNat :
    dirichletDivideNat (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
      dirichletDivideNat (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = 1 := by
  rw [← dirichletDivideNat_mul,ArithmeticFunction.coe_moebius_mul_coe_zeta,dirichletDivideNat_one]

/-- The exact a_N = (mu/n) * h_N convolution identity. -/
theorem gyDirichletCoeff_convolution (N : ℕ) :
    gyDirichletCoeff N =
      dirichletDivideNat (ArithmeticFunction.moebius : ArithmeticFunction ℝ)*gyConvolutionKernel N := by
  rw [gyConvolutionKernel,← mul_assoc,
    mul_comm (dirichletDivideNat (ArithmeticFunction.moebius : ArithmeticFunction ℝ)),mul_assoc,
    moebiusDivNat_mul_reciprocalNat,mul_one]

@[simp] theorem gyConvolutionKernel_one (N : ℕ) : gyConvolutionKernel N 1 = 1 := by
  simp [gyConvolutionKernel,gyDirichletCoeff_apply,dirichletDivideNat_apply]

theorem gyMassPartial_eq_coefficient_sum (x N : ℕ) :
    gyMassPartial x N = ∑ n ∈ Finset.Icc 1 x, gyDirichletCoeff N n := by
  simp [gyMassPartial,gyUnitDivisors,gyDirichletCoeff_apply,Finset.sum_filter,muR]

theorem gyLogPartial_eq_coefficient_sum (x N : ℕ) :
    gyLogPartial x N = ∑ n ∈ Finset.Icc 1 x,
      gyDirichletCoeff N n*Real.log ((x : ℝ)/(n : ℝ)) := by
  simp [gyLogPartial,gyUnitDivisors,gyDirichletCoeff_apply,Finset.sum_filter,muR,ite_mul]

end GoldbachChowla
