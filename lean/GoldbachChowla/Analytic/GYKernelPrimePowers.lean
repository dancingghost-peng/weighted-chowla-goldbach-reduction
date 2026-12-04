import GoldbachChowla.Analytic.GYConvolution

/-! Multiplicativity and exact prime-power values of the actual GY
convolution kernel. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

theorem dirichletDivideNat_isMultiplicative {f : ArithmeticFunction ℝ}
    (hf : f.IsMultiplicative) : (dirichletDivideNat f).IsMultiplicative := by
  refine ⟨by simpa using hf.1,?_⟩
  intro m n hmn
  simp only [dirichletDivideNat_apply,hf.map_mul_of_coprime hmn,Nat.cast_mul,
    div_eq_mul_inv,mul_inv_rev]
  ring

theorem gyDirichletCoeff_isMultiplicative (N : ℕ) : (gyDirichletCoeff N).IsMultiplicative := by
  refine ⟨by simp,?_⟩
  intro m n hmn
  have hmμ := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn
  simp only [gyDirichletCoeff_apply,Nat.coprime_mul_iff_left,hmμ,Nat.totient_mul hmn,
    Int.cast_mul,Nat.cast_mul]
  split_ifs <;> simp_all [div_mul_div_comm]

theorem gyConvolutionKernel_isMultiplicative (N : ℕ) :
    (gyConvolutionKernel N).IsMultiplicative :=
  (gyDirichletCoeff_isMultiplicative N).mul
    (dirichletDivideNat_isMultiplicative ArithmeticFunction.isMultiplicative_zeta.natCast)

def gyScaledDirichletCoeff (N : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => (n : ℝ)*gyDirichletCoeff N n,by simp⟩

@[simp] theorem gyScaledDirichletCoeff_apply (N n : ℕ) :
    gyScaledDirichletCoeff N n = (n : ℝ)*gyDirichletCoeff N n := rfl

theorem dirichletDivideNat_gyScaled (N : ℕ) :
    dirichletDivideNat (gyScaledDirichletCoeff N) = gyDirichletCoeff N := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  · change ((n : ℝ)*gyDirichletCoeff N n)/(n : ℝ) = gyDirichletCoeff N n
    exact mul_div_cancel_left₀ _ (show (n : ℝ) ≠ 0 by exact_mod_cast hn)

theorem gyConvolutionKernel_eq_scaled (N : ℕ) :
    gyConvolutionKernel N =
      dirichletDivideNat (gyScaledDirichletCoeff N*(ArithmeticFunction.zeta : ArithmeticFunction ℝ)) := by
  rw [dirichletDivideNat_mul,dirichletDivideNat_gyScaled]
  rfl

theorem gyConvolutionKernel_divisor_sum (N n : ℕ) :
    gyConvolutionKernel N n = (∑ d ∈ n.divisors, gyScaledDirichletCoeff N d)/(n : ℝ) := by
  rw [gyConvolutionKernel_eq_scaled,dirichletDivideNat_apply,ArithmeticFunction.coe_mul_zeta_apply]

@[simp] theorem gyScaledDirichletCoeff_one (N : ℕ) : gyScaledDirichletCoeff N 1 = 1 := by
  simp

theorem gyScaledDirichletCoeff_prime (N p : ℕ) (hp : p.Prime) :
    gyScaledDirichletCoeff N p = if p ∣ N then 0 else -(p : ℝ)/((p : ℝ)-1) := by
  rw [gyScaledDirichletCoeff_apply,gyDirichletCoeff_apply,
    ArithmeticFunction.moebius_apply_prime hp,Nat.totient_prime hp]
  simp only [hp.coprime_iff_not_dvd]
  by_cases hpN : p ∣ N <;> simp [hpN,Nat.cast_sub hp.one_le,Nat.cast_one]
  ring

theorem gyScaledDirichletCoeff_prime_pow_add_two (N p k : ℕ) (hp : p.Prime) :
    gyScaledDirichletCoeff N (p^(k+2)) = 0 := by
  simp [gyScaledDirichletCoeff_apply,gyDirichletCoeff_apply,
    ArithmeticFunction.moebius_apply_prime_pow hp (by omega : k+2 ≠ 0),
    show k+2 ≠ 1 by omega]

/-- For k>0, h_N(p^k)=p^(-k) if p divides N, and
-1/((p-1)p^k) otherwise. -/
theorem gyConvolutionKernel_prime_pow_succ (N p k : ℕ) (hp : p.Prime) :
    gyConvolutionKernel N (p^(k+1)) =
      if p ∣ N then 1/(p : ℝ)^(k+1) else
        -1/(((p : ℝ)-1)*(p : ℝ)^(k+1)) := by
  rw [gyConvolutionKernel_divisor_sum,Nat.sum_divisors_prime_pow hp,
    Finset.sum_range_succ',Finset.sum_range_succ']
  simp only [pow_zero,gyScaledDirichletCoeff_one]
  have hz : ∑ i ∈ Finset.range k, gyScaledDirichletCoeff N (p^(i+1+1)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simpa only [Nat.add_assoc] using gyScaledDirichletCoeff_prime_pow_add_two N p i hp
  rw [hz]
  simp only [zero_add,pow_one]
  rw [gyScaledDirichletCoeff_prime N p hp]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℝ)-1 ≠ 0 := by
    have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  by_cases hpN : p ∣ N
  · simp [hpN]
  · simp only [hpN,↓reduceIte,Nat.cast_pow]
    field_simp [hp0,hp1]
    ring

end GoldbachChowla
