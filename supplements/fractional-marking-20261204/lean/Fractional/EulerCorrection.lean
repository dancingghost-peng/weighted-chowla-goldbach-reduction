import Fractional.UniformSieve
import Mathlib.Tactic

/-! Prime-power values of the literal global correction kernel. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.PublicSupplement.Fractional

def reciprocalMoebiusAF : ArithmeticFunction ℝ :=
  dirichletDivideNat (ArithmeticFunction.moebius : ArithmeticFunction ℝ)

@[simp] theorem reciprocalMoebiusAF_one : reciprocalMoebiusAF 1 = 1 := by
  simp [reciprocalMoebiusAF, dirichletDivideNat_apply]

theorem reciprocalMoebiusAF_prime {p : ℕ} (hp : p.Prime) :
    reciprocalMoebiusAF p = -1/(p : ℝ) := by
  simp [reciprocalMoebiusAF, dirichletDivideNat_apply,
    ArithmeticFunction.intCoe_apply, ArithmeticFunction.moebius_apply_prime hp]

theorem reciprocalMoebiusAF_prime_pow_add_two {p : ℕ} (hp : p.Prime) (k : ℕ) :
    reciprocalMoebiusAF (p^(k+2)) = 0 := by
  simp [reciprocalMoebiusAF, dirichletDivideNat_apply,
    ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.moebius_apply_prime_pow hp (by omega : k+2 ≠ 0),
    show k+2 ≠ 1 by omega]

theorem arithmeticFunction_mul_primePow (f g : ArithmeticFunction ℝ)
    {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (f*g) (p^e) = ∑ i ∈ Finset.range (e+1), f (p^i)*g (p^(e-i)) := by
  rw [ArithmeticFunction.mul_apply]
  calc
    _ = ∑ d ∈ (p^e).divisors, f d*g (p^e/d) :=
      Nat.sum_divisorsAntidiagonal (fun a b => f a*g b)
    _ = _ := by
      rw [Nat.sum_divisors_prime_pow hp]
      apply Finset.sum_congr rfl
      intro i hi
      have hie : i ≤ e := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hdiv : p^e/p^i = p^(e-i) := by
        have heq : p^e = p^(e-i)*p^i := by rw [← pow_add, Nat.sub_add_cancel hie]
        rw [heq, Nat.mul_div_cancel _ (pow_pos hp.pos i)]
      rw [hdiv]

theorem mul_reciprocalMoebius_primePow_succ (f : ArithmeticFunction ℝ)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f*reciprocalMoebiusAF) (p^(k+1)) =
      f (p^(k+1))-f (p^k)/(p : ℝ) := by
  rw [mul_comm f reciprocalMoebiusAF, arithmeticFunction_mul_primePow _ _ hp]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hz : (∑ i ∈ Finset.range k,
      reciprocalMoebiusAF (p^(i+1+1))*f (p^(k+1-(i+1+1)))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [show i+1+1=i+2 by omega, reciprocalMoebiusAF_prime_pow_add_two hp]
  rw [hz]
  simp [reciprocalMoebiusAF_prime hp, div_eq_mul_inv]
  ring

@[simp] theorem twoRootSelbergAF_one (N : ℕ) : twoRootSelbergAF N 1 = 1 := by simp

theorem twoRootSelbergAF_prime (N : ℕ) {p : ℕ} (hp : p.Prime) :
    twoRootSelbergAF N p = twoRootSelbergLocal N p := by
  simp [twoRootSelbergAF_apply, twoRootSelbergTerm, hp.squarefree, hp]

theorem twoRootSelbergAF_prime_pow_add_two (N : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    twoRootSelbergAF N (p^(k+2)) = 0 := by
  rw [twoRootSelbergAF_eq_moebiusSquare]
  simp [ArithmeticFunction.pmul_apply,
    ArithmeticFunction.ppow_apply (by norm_num : 0 < 2), ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.moebius_apply_prime_pow hp (by omega : k+2 ≠ 0),
    show k+2 ≠ 1 by omega]

theorem twoRootCorrectionAF_eq (N : ℕ) :
    twoRootCorrectionAF N = (twoRootSelbergAF N*reciprocalMoebiusAF)*reciprocalMoebiusAF := rfl

@[simp] theorem twoRootCorrectionAF_one (N : ℕ) : twoRootCorrectionAF N 1 = 1 := by
  simp [twoRootCorrectionAF_eq]

theorem twoRootCorrectionAF_prime (N : ℕ) {p : ℕ} (hp : p.Prime) :
    twoRootCorrectionAF N p = twoRootEulerC1 N p := by
  have h1 := mul_reciprocalMoebius_primePow_succ
    (twoRootSelbergAF N*reciprocalMoebiusAF) hp 0
  have h2 := mul_reciprocalMoebius_primePow_succ (twoRootSelbergAF N) hp 0
  simpa [twoRootCorrectionAF_eq, twoRootEulerC1, twoRootSelbergAF_prime N hp] using
    h1.trans (by rw [h2]; simp [twoRootSelbergAF_prime N hp]; ring)

theorem twoRootCorrectionAF_prime_pow_add_two (N : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    twoRootCorrectionAF N (p^(k+2)) =
      twoRootSelbergAF N (p^(k+2))-
        2*twoRootSelbergAF N (p^(k+1))/(p : ℝ)+
        twoRootSelbergAF N (p^k)/(p : ℝ)^2 := by
  rw [twoRootCorrectionAF_eq]
  have h0 := mul_reciprocalMoebius_primePow_succ
    (twoRootSelbergAF N*reciprocalMoebiusAF) hp (k+1)
  rw [show k+2=k+1+1 by omega, h0,
    mul_reciprocalMoebius_primePow_succ _ hp (k+1),
    mul_reciprocalMoebius_primePow_succ _ hp k]
  ring

theorem twoRootCorrectionAF_prime_square (N : ℕ) {p : ℕ} (hp : p.Prime) :
    twoRootCorrectionAF N (p^2) = twoRootEulerC2 N p := by
  have hh := twoRootCorrectionAF_prime_pow_add_two N hp 0
  simpa [twoRootSelbergAF_prime_pow_add_two N hp, twoRootSelbergAF_prime N hp,
    twoRootEulerC2, sub_eq_add_neg, add_comm] using hh

theorem twoRootCorrectionAF_prime_cube (N : ℕ) {p : ℕ} (hp : p.Prime) :
    twoRootCorrectionAF N (p^3) = twoRootEulerC3 N p := by
  have hh := twoRootCorrectionAF_prime_pow_add_two N hp 1
  simpa [twoRootSelbergAF_prime_pow_add_two N hp, twoRootSelbergAF_prime N hp,
    twoRootEulerC3] using hh

theorem twoRootCorrectionAF_prime_pow_add_four (N : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    twoRootCorrectionAF N (p^(k+4)) = 0 := by
  have hh := twoRootCorrectionAF_prime_pow_add_two N hp (k+2)
  simpa [show k+2+2=k+4 by omega, show k+2+1=(k+1)+2 by omega,
    twoRootSelbergAF_prime_pow_add_two N hp] using hh

end GoldbachChowla.PublicSupplement.Fractional
