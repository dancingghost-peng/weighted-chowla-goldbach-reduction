import GoldbachChowla.Analytic.TotientSquareTail

/-! An elementary second moment of the genuine divisor count. This pays
the Cauchy cost of the square correction without a distribution input. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

def divisorCountAF : ArithmeticFunction ℝ :=
  ⟨fun n => (n.divisors.card : ℝ), by simp⟩

theorem divisorCountAF_nonneg (n : ℕ) : 0 ≤ divisorCountAF n := Nat.cast_nonneg _

theorem divisorCountAF_multiplicative : divisorCountAF.IsMultiplicative := by
  constructor
  · simp [divisorCountAF]
  · intro m n hmn
    have h := ArithmeticFunction.isMultiplicative_sigma (k := 0)
    have hm := h.map_mul_of_coprime hmn
    simpa only [ArithmeticFunction.sigma_zero_apply, divisorCountAF,
      ArithmeticFunction.coe_mk, Nat.cast_mul] using congrArg (fun x : ℕ => (x : ℝ)) hm

theorem divisorCountAF_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    divisorCountAF (p^e) = (e+1 : ℕ) := by
  simp [divisorCountAF, Nat.divisors_prime_pow hp]

def divisorQuadAF : ArithmeticFunction ℝ := divisorCountAF * divisorCountAF

theorem divisorQuadAF_apply (n : ℕ) : divisorQuadAF n =
    ∑ d ∈ n.divisors, divisorCountAF d * divisorCountAF (n/d) := by
  rw [divisorQuadAF, ArithmeticFunction.mul_apply]
  exact Nat.sum_divisorsAntidiagonal (fun a b => divisorCountAF a * divisorCountAF b)

theorem divisorQuadAF_nonneg (n : ℕ) : 0 ≤ divisorQuadAF n := by
  rw [divisorQuadAF_apply]
  exact Finset.sum_nonneg (fun d _ => mul_nonneg
    (divisorCountAF_nonneg d) (divisorCountAF_nonneg (n/d)))

theorem divisorCountAF_square_le_quad_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (divisorCountAF (p^e))^2 ≤ divisorQuadAF (p^e) := by
  rw [divisorQuadAF_apply, Nat.sum_divisors_prime_pow hp,
    divisorCountAF_prime_pow hp]
  calc
    _ = ∑ _i ∈ Finset.range (e+1), ((e+1 : ℕ) : ℝ) := by simp; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      have hie : i ≤ e := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hdiv : p^e / p^i = p^(e-i) := by
        have heq : p^e = p^(e-i)*p^i := by rw [← pow_add, Nat.sub_add_cancel hie]
        rw [heq, Nat.mul_div_cancel _ (pow_pos hp.pos i)]
      rw [hdiv, divisorCountAF_prime_pow hp, divisorCountAF_prime_pow hp]
      have hier : (i : ℝ) ≤ e := by exact_mod_cast hie
      push_cast
      rw [Nat.cast_sub hie]
      nlinarith [mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i)
        (sub_nonneg.mpr hier)]

theorem divisorCountAF_square_le_quad (n : ℕ) :
    (divisorCountAF n)^2 ≤ divisorQuadAF n := by
  by_cases hn : n = 0
  · subst n
    simp [divisorCountAF, divisorQuadAF]
  have hf := divisorCountAF_multiplicative.ppow (k := 2)
  have hg := divisorCountAF_multiplicative.mul divisorCountAF_multiplicative
  have hpow : (divisorCountAF.ppow 2) n = (divisorCountAF n)^2 :=
    ArithmeticFunction.ppow_apply (by norm_num : 0 < 2)
  rw [← hpow, hf.multiplicative_factorization _ hn]
  change _ ≤ (divisorCountAF*divisorCountAF) n
  rw [hg.multiplicative_factorization _ hn]
  simp only [Finsupp.prod, Nat.support_factorization]
  apply Finset.prod_le_prod₀
  · intro p _
    rw [ArithmeticFunction.ppow_apply (by norm_num : 0 < 2)]
    exact sq_nonneg _
  · intro p hp
    rw [ArithmeticFunction.ppow_apply (by norm_num : 0 < 2)]
    exact divisorCountAF_square_le_quad_prime_pow (Nat.prime_of_mem_primeFactors hp) _

theorem divisorCountAF_eq_sum (n : ℕ) :
    divisorCountAF n = ∑ _d ∈ n.divisors, (1 : ℝ) := by simp [divisorCountAF]

def realHarmonic (N : ℕ) : ℝ := ∑ d ∈ Finset.Icc 1 N, 1/(d : ℝ)

theorem realHarmonic_nonneg (N : ℕ) : 0 ≤ realHarmonic N :=
  Finset.sum_nonneg (fun _ _ => by positivity)

theorem realHarmonic_eq (N : ℕ) : realHarmonic N = (harmonic N : ℝ) := by
  simp [realHarmonic, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

theorem divisorCountAF_reciprocal_sum_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, divisorCountAF n/(n : ℝ)) ≤ (realHarmonic N)^2 := by
  have hexpand : (∑ n ∈ Finset.Icc 1 N, divisorCountAF n/(n : ℝ)) =
      ∑ n ∈ Finset.Icc 1 N, (1/(n : ℝ))*∑ _d ∈ n.divisors, (1 : ℝ) := by
    apply Finset.sum_congr rfl
    intro n _
    rw [← divisorCountAF_eq_sum]
    ring
  rw [hexpand, paper_generic_divisor_double_sum]
  simp only [one_mul]
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 N, (1/(d : ℝ))*(harmonic N : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      exact paper_reciprocal_multiples_le_harmonic
        (by have h := (Finset.mem_Icc.mp hd).1; omega) N
    _ = _ := by rw [← Finset.sum_mul, ← realHarmonic_eq]; change realHarmonic N*realHarmonic N = _; ring

theorem divisorCountAF_sum_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, divisorCountAF n) ≤ (N : ℝ)*realHarmonic N := by
  simp_rw [divisorCountAF_eq_sum]
  simpa [realHarmonic] using
    paper_generic_divisor_mean_bound (fun _ => (1 : ℝ)) (fun _ => by norm_num) N

theorem realHarmonic_mono {M N : ℕ} (hMN : M ≤ N) : realHarmonic M ≤ realHarmonic N := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.Icc_subset_Icc le_rfl hMN
  · intro n _ _
    positivity

theorem divisor_convolution_prefix (f g : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, f d*g (n/d)) =
      ∑ d ∈ Finset.Icc 1 N, f d*∑ k ∈ Finset.Icc 1 (N/d), g k := by
  have hexpand : (∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, f d*g (n/d)) =
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N,
        if d ∣ n then f d*g (n/d) else 0 := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [paper_divisors_eq_filter_Icc (Finset.mem_Icc.mp hn).1
      (Finset.mem_Icc.mp hn).2, Finset.sum_filter]
  rw [hexpand, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  have hdpos : 0 < d := by have h := (Finset.mem_Icc.mp hd).1; omega
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  rw [paper_multiples_weighted_sum hdpos N (fun n => g (n/d))]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm d k, Nat.mul_div_cancel _ hdpos]

theorem divisorQuadAF_sum_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, divisorQuadAF n) ≤ (N : ℝ)*(realHarmonic N)^3 := by
  simp_rw [divisorQuadAF_apply]
  rw [divisor_convolution_prefix]
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 N,
        divisorCountAF d*((N : ℝ)/(d : ℝ)*realHarmonic N) := by
      apply Finset.sum_le_sum
      intro d _
      apply mul_le_mul_of_nonneg_left _ (divisorCountAF_nonneg d)
      calc
        _ ≤ ((N/d : ℕ) : ℝ)*realHarmonic (N/d) := divisorCountAF_sum_le (N/d)
        _ ≤ _ := mul_le_mul Nat.cast_div_le
          (realHarmonic_mono (Nat.div_le_self N d))
          (realHarmonic_nonneg (N/d)) (by positivity)
    _ = ((N : ℝ)*realHarmonic N)*
        (∑ d ∈ Finset.Icc 1 N, divisorCountAF d/(d : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ ≤ ((N : ℝ)*realHarmonic N)*(realHarmonic N)^2 :=
      mul_le_mul_of_nonneg_left (divisorCountAF_reciprocal_sum_le N)
        (mul_nonneg (Nat.cast_nonneg N) (realHarmonic_nonneg N))
    _ = _ := by ring

theorem divisorCount_second_moment (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ))^2) ≤
      (N : ℝ)*(1+Real.log N)^3 := by
  have h := (Finset.sum_le_sum (fun n (_ : n ∈ Finset.Icc 1 N) =>
    divisorCountAF_square_le_quad n)).trans (divisorQuadAF_sum_le N)
  change (∑ n ∈ Finset.Icc 1 N, (divisorCountAF n)^2) ≤ _
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
  apply pow_le_pow_left₀ (realHarmonic_nonneg N)
  rw [realHarmonic_eq]
  exact harmonic_le_one_add_log N

end GoldbachChowla
