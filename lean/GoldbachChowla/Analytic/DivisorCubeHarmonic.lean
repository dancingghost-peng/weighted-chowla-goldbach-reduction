import GoldbachChowla.Analytic.DivisorSecondMoment

/-! The genuine cubed divisor envelope is bounded by an eightfold divisor
convolution. Its reciprocal prefix sum costs only eight harmonic powers,
as required by the weighted Cauchy step in the complementary tail. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

def divisorOctAF : ArithmeticFunction ℝ := divisorQuadAF * divisorQuadAF

theorem divisorOctAF_apply (n : ℕ) : divisorOctAF n =
    ∑ d ∈ n.divisors, divisorQuadAF d * divisorQuadAF (n/d) := by
  rw [divisorOctAF, ArithmeticFunction.mul_apply]
  exact Nat.sum_divisorsAntidiagonal (fun a b => divisorQuadAF a * divisorQuadAF b)

theorem divisorCountAF_cube_le_oct_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (divisorCountAF (p^e))^3 ≤ divisorOctAF (p^e) := by
  rw [divisorOctAF_apply, Nat.sum_divisors_prime_pow hp,
    divisorCountAF_prime_pow hp]
  calc
    _ = ∑ _i ∈ Finset.range (e+1), ((e+1 : ℕ) : ℝ)^2 := by simp; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      have hie : i ≤ e := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hdiv : p^e / p^i = p^(e-i) := by
        have heq : p^e = p^(e-i)*p^i := by rw [← pow_add, Nat.sub_add_cancel hie]
        rw [heq, Nat.mul_div_cancel _ (pow_pos hp.pos i)]
      rw [hdiv]
      have hleft := divisorCountAF_square_le_quad_prime_pow hp i
      have hright := divisorCountAF_square_le_quad_prime_pow hp (e-i)
      rw [divisorCountAF_prime_pow hp] at hleft hright
      have hprod := mul_le_mul hleft hright (sq_nonneg _) (divisorQuadAF_nonneg _)
      have hier : (i : ℝ) ≤ e := by exact_mod_cast hie
      have hbase : (e+1 : ℝ) ≤ (i+1 : ℝ)*((e-i : ℕ)+1 : ℝ) := by
        rw [Nat.cast_sub hie]
        nlinarith [mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i)
          (sub_nonneg.mpr hier)]
      have hsquare := mul_le_mul hbase hbase (by positivity) (by positivity)
      push_cast at hprod
      calc
        _ ≤ ((i+1 : ℝ)*((e-i : ℕ)+1 : ℝ))^2 := by
          push_cast at hsquare ⊢
          nlinarith only [hsquare]
        _ = (i+1 : ℝ)^2*((e-i : ℕ)+1 : ℝ)^2 := by ring
        _ ≤ _ := hprod

theorem divisorCountAF_cube_le_oct (n : ℕ) :
    (divisorCountAF n)^3 ≤ divisorOctAF n := by
  by_cases hn : n = 0
  · subst n
    simp [divisorCountAF, divisorOctAF]
  have hf := divisorCountAF_multiplicative.ppow (k := 3)
  have hq := divisorCountAF_multiplicative.mul divisorCountAF_multiplicative
  have hg := hq.mul hq
  have hpow : (divisorCountAF.ppow 3) n = (divisorCountAF n)^3 :=
    ArithmeticFunction.ppow_apply (by norm_num : 0 < 3)
  rw [← hpow, hf.multiplicative_factorization _ hn]
  change _ ≤ ((divisorCountAF*divisorCountAF)*(divisorCountAF*divisorCountAF)) n
  rw [hg.multiplicative_factorization _ hn]
  simp only [Finsupp.prod, Nat.support_factorization]
  apply Finset.prod_le_prod₀
  · intro p _
    rw [ArithmeticFunction.ppow_apply (by norm_num : 0 < 3)]
    exact pow_nonneg (divisorCountAF_nonneg _) _
  · intro p hp
    rw [ArithmeticFunction.ppow_apply (by norm_num : 0 < 3)]
    exact divisorCountAF_cube_le_oct_prime_pow (Nat.prime_of_mem_primeFactors hp) _

theorem reciprocal_divisor_convolution_prefix (f g : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (∑ d ∈ n.divisors, f d*g (n/d))/(n : ℝ)) =
      ∑ d ∈ Finset.Icc 1 N, (f d/(d : ℝ))*
        ∑ k ∈ Finset.Icc 1 (N/d), g k/(k : ℝ) := by
  have heq : (∑ n ∈ Finset.Icc 1 N, (∑ d ∈ n.divisors, f d*g (n/d))/(n : ℝ)) =
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors,
        (f d/(d : ℝ))*(g (n/d)/(n/d : ℕ)) := by
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d hd
    rw [div_mul_div_comm, ← Nat.cast_mul,
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  rw [heq]
  exact divisor_convolution_prefix (fun n => f n/(n : ℝ))
    (fun n => g n/(n : ℝ)) N

theorem reciprocal_divisor_convolution_sum_le (f g : ℕ → ℝ) (N : ℕ)
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) :
    (∑ n ∈ Finset.Icc 1 N, (∑ d ∈ n.divisors, f d*g (n/d))/(n : ℝ)) ≤
      (∑ d ∈ Finset.Icc 1 N, f d/(d : ℝ))*
        (∑ k ∈ Finset.Icc 1 N, g k/(k : ℝ)) := by
  rw [reciprocal_divisor_convolution_prefix, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro d _
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (hf d) (Nat.cast_nonneg d))
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.div_le_self N d))
  intro k _ _
  exact div_nonneg (hg k) (Nat.cast_nonneg k)

theorem divisorQuadAF_reciprocal_sum_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, divisorQuadAF n/(n : ℝ)) ≤ (realHarmonic N)^4 := by
  simp_rw [divisorQuadAF_apply]
  have h := reciprocal_divisor_convolution_sum_le divisorCountAF divisorCountAF N
    divisorCountAF_nonneg divisorCountAF_nonneg
  apply h.trans
  have hb := divisorCountAF_reciprocal_sum_le N
  have hpos : 0 ≤ ∑ n ∈ Finset.Icc 1 N, divisorCountAF n/(n : ℝ) :=
    Finset.sum_nonneg (fun n _ => div_nonneg (divisorCountAF_nonneg n) (Nat.cast_nonneg n))
  have hh := mul_le_mul hb hb hpos (sq_nonneg _)
  nlinarith only [hh]

theorem divisorOctAF_reciprocal_sum_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, divisorOctAF n/(n : ℝ)) ≤ (realHarmonic N)^8 := by
  simp_rw [divisorOctAF_apply]
  have h := reciprocal_divisor_convolution_sum_le divisorQuadAF divisorQuadAF N
    divisorQuadAF_nonneg divisorQuadAF_nonneg
  apply h.trans
  have hb := divisorQuadAF_reciprocal_sum_le N
  have hpos : 0 ≤ ∑ n ∈ Finset.Icc 1 N, divisorQuadAF n/(n : ℝ) :=
    Finset.sum_nonneg (fun n _ => div_nonneg (divisorQuadAF_nonneg n) (Nat.cast_nonneg n))
  have hh := mul_le_mul hb hb hpos (pow_nonneg (realHarmonic_nonneg N) _)
  nlinarith only [hh]

theorem divisorCount_cube_reciprocal_sum (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ))^3/(n : ℝ)) ≤
      (1+Real.log N)^8 := by
  change (∑ n ∈ Finset.Icc 1 N, (divisorCountAF n)^3/(n : ℝ)) ≤ _
  apply ((Finset.sum_le_sum (fun n (_ : n ∈ Finset.Icc 1 N) =>
    div_le_div_of_nonneg_right (divisorCountAF_cube_le_oct n) (Nat.cast_nonneg n))).trans
      (divisorOctAF_reciprocal_sum_le N)).trans
  apply pow_le_pow_left₀ (realHarmonic_nonneg N)
  rw [realHarmonic_eq]
  exact harmonic_le_one_add_log N

end GoldbachChowla
