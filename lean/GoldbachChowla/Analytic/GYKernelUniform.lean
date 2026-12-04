import GoldbachChowla.Analytic.GYKernelSummability
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Uniform bounds on the actual correction kernel: a squared-logarithm
bound for its absolute mass and an arbitrarily small N-power for its
quarter moment. -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped BigOperators

namespace GoldbachChowla

theorem reciprocalNat_zeta_apply (n : ℕ) :
    dirichletDivideNat (ArithmeticFunction.zeta : ArithmeticFunction ℝ) n = 1/(n : ℝ) := by
  by_cases hn : n = 0
  · simp [hn]
  · simp [dirichletDivideNat_apply,ArithmeticFunction.zeta_apply_ne hn]

theorem prime_reciprocal_product_le_log (N : ℕ) (hN : N ≠ 0) :
    (∏ p ∈ N.primeFactors, (1+1/(p : ℝ))) ≤ 1+Real.log N := by
  let R : ℕ := ∏ p ∈ N.primeFactors, p
  have hR : Squarefree R := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hpq
      apply Nat.coprime_iff_isRelPrime.mp
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq
    · intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).squarefree
  have hRdiv : R ∣ N := Nat.prod_primeFactors_dvd N
  have hpf : R.primeFactors = N.primeFactors := Nat.primeFactors_prod_primeFactors N
  have hp := (dirichletDivideNat_isMultiplicative ArithmeticFunction.isMultiplicative_zeta.natCast).prodPrimeFactors_one_add_of_squarefree hR
  have he : (∏ p ∈ N.primeFactors, (1+1/(p : ℝ))) = ∑ d ∈ R.divisors, 1/(d : ℝ) := by
    simpa only [hpf,reciprocalNat_zeta_apply] using hp
  rw [he]
  have hsub : R.divisors ⊆ Finset.Icc 1 N := by
    intro d hd
    have hdpos := Nat.pos_of_mem_divisors hd
    have hdN : d ∣ N := (Nat.mem_divisors.mp hd).1.trans hRdiv
    exact Finset.mem_Icc.mpr ⟨hdpos,Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdN⟩
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 N, 1/(d : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1+Real.log N := by
      simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using
        harmonic_le_one_add_log N

theorem gyKernelBadProduct_zero_bound (N : ℕ) (hN : N ≠ 0) :
    gyKernelBadProduct N 0 ≤ (1+Real.log N)^2 := by
  have hlocal : ∀ p ∈ N.primeFactors, gyKernelBadFactor 0 p ≤ (1+1/(p : ℝ))^2 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ)-1 ≠ 0 := by linarith
    have he : gyKernelBadFactor 0 p = (p : ℝ)/((p : ℝ)-1) := by
      unfold gyKernelBadFactor gyKernelLocalRatio
      rw [show (0 : ℝ)-1 = -1 by norm_num,Real.rpow_neg_one]
      field_simp [hp0,hp1]
    rw [he]
    apply (div_le_iff₀ (by linarith : 0 < (p : ℝ)-1)).mpr
    have hh : 1/(p : ℝ) ≥ 0 := by positivity
    have hhp : (1/(p : ℝ))*(p : ℝ) = 1 := one_div_mul_cancel hp0
    nlinarith [sq_nonneg (1/(p : ℝ))]
  have hprod : gyKernelBadProduct N 0 ≤ (∏ p ∈ N.primeFactors, (1+1/(p : ℝ)))^2 := by
    unfold gyKernelBadProduct
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod₀
      (fun p hp => zero_le_one.trans (gyKernelBadFactor_ge_one (by norm_num) (Nat.prime_of_mem_primeFactors hp))) hlocal
  apply hprod.trans
  have hnonneg : 0 ≤ ∏ p ∈ N.primeFactors, (1+1/(p : ℝ)) := by positivity
  exact pow_le_pow_left₀ hnonneg (prime_reciprocal_product_le_log N hN) 2

theorem gyKernelBadFactor_uniform {θ : ℝ} (hθ : θ ≤ 1/4) {p : ℕ} (hp : p.Prime) :
    gyKernelBadFactor θ p ≤ (1-gyQuarterRatio)⁻¹ := by
  apply (inv_le_inv₀ (by linarith [gyKernelLocalRatio_lt_one (by linarith : θ < 1) hp])
    (sub_pos.mpr gyQuarterRatio_lt_one)).mpr
  linarith [gyKernelLocalRatio_le_uniform hθ hp]

theorem gyKernelBadProduct_rpow_bound {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ N : ℕ, N ≠ 0 → ∀ θ : ℝ, θ ≤ 1/4 → gyKernelBadProduct N θ ≤ C*(N : ℝ)^η := by
  let K : ℝ := (1-gyQuarterRatio)⁻¹
  have hK : 1 ≤ K := by
    have hr : 0 < gyQuarterRatio := Real.rpow_pos_of_pos (by norm_num) _
    exact (one_le_inv₀ (sub_pos.mpr gyQuarterRatio_lt_one)).mpr (by linarith)
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((tendsto_rpow_atTop hη).eventually_ge_atTop K)
  obtain ⟨M,hM⟩ := exists_nat_ge R
  refine ⟨K^M,by positivity,?_⟩
  intro N hN θ hθ
  have hloc : ∀ p ∈ N.primeFactors,
      gyKernelBadFactor θ p ≤ (if p < M then K else 1)*(p : ℝ)^η := by
    intro p hp
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hpη : 1 ≤ (p : ℝ)^η := Real.one_le_rpow (by exact_mod_cast hpprime.one_le) hη.le
    by_cases hpM : p < M
    · simp only [hpM,↓reduceIte]
      exact (gyKernelBadFactor_uniform hθ hpprime).trans (le_mul_of_one_le_right (by linarith) hpη)
    · simp only [hpM,↓reduceIte,one_mul]
      apply (gyKernelBadFactor_uniform hθ hpprime).trans
      exact hR p (hM.trans (by exact_mod_cast (Nat.le_of_not_gt hpM)))
  have hsmall : (∏ p ∈ N.primeFactors, if p < M then K else 1) ≤ K^M := by
    rw [← Finset.prod_filter,Finset.prod_const]
    have hsub : N.primeFactors.filter (fun p => p < M) ⊆ Finset.range M := by
      intro p hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    exact pow_le_pow_right₀ hK ((Finset.card_le_card hsub).trans_eq (Finset.card_range M))
  have hpower : (∏ p ∈ N.primeFactors, (p : ℝ)^η) ≤ (N : ℝ)^η := by
    rw [Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p),← Nat.cast_prod]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd N))) hη.le
  calc
    gyKernelBadProduct N θ ≤ ∏ p ∈ N.primeFactors, ((if p < M then K else 1)*(p : ℝ)^η) :=
      Finset.prod_le_prod₀
        (fun p hp => zero_le_one.trans (gyKernelBadFactor_ge_one hθ (Nat.prime_of_mem_primeFactors hp))) hloc
    _ = (∏ p ∈ N.primeFactors, if p < M then K else 1)*(∏ p ∈ N.primeFactors, (p : ℝ)^η) := Finset.prod_mul_distrib
    _ ≤ K^M*(N : ℝ)^η := mul_le_mul hsmall hpower (by positivity) (by positivity)

end GoldbachChowla
