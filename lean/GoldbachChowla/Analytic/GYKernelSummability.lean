import GoldbachChowla.Analytic.GYKernelMoments
import GoldbachChowla.Analytic.NonnegativeEulerProducts

/-! Absolute summability of the actual GY kernel and its quarter moment.
The bad-prime dependence is an explicit finite product over prime divisors
of N; no local or global summability assumption is an input. -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped BigOperators

namespace GoldbachChowla

def gyQuarterRatio : ℝ := (2 : ℝ)^(-(3 : ℝ)/4)
def gyMomentMajorantConstant : ℝ := 2/(1-gyQuarterRatio)
def gyMomentMajorant (n : ℕ) : ℝ := gyMomentMajorantConstant*(n : ℝ)^(-(7 : ℝ)/4)
def gyKernelBadFactor (θ : ℝ) (p : ℕ) : ℝ := (1-gyKernelLocalRatio θ p)⁻¹
def gyKernelBadProduct (N : ℕ) (θ : ℝ) : ℝ := ∏ p ∈ N.primeFactors, gyKernelBadFactor θ p

theorem gyQuarterRatio_lt_one : gyQuarterRatio < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

theorem gyMomentMajorantConstant_pos : 0 < gyMomentMajorantConstant := by
  unfold gyMomentMajorantConstant
  exact div_pos (by norm_num) (sub_pos.mpr gyQuarterRatio_lt_one)

theorem gyMomentMajorant_nonneg (n : ℕ) : 0 ≤ gyMomentMajorant n :=
  mul_nonneg gyMomentMajorantConstant_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem gyMomentMajorant_summable : Summable gyMomentMajorant :=
  (Real.summable_nat_rpow.mpr (by norm_num : -(7 : ℝ)/4 < -1)).mul_left _

theorem gyKernelLocalRatio_le_quarter {θ : ℝ} (hθ : θ ≤ 1/4) {p : ℕ} (hp : p.Prime) :
    gyKernelLocalRatio θ p ≤ (p : ℝ)^(-(3 : ℝ)/4) := by
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) (by linarith)

theorem gyKernelLocalRatio_le_uniform {θ : ℝ} (hθ : θ ≤ 1/4) {p : ℕ} (hp : p.Prime) :
    gyKernelLocalRatio θ p ≤ gyQuarterRatio := by
  apply (gyKernelLocalRatio_le_quarter hθ hp).trans
  exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp.two_le) (by norm_num)

theorem gyKernelBadFactor_ge_one {θ : ℝ} (hθ : θ ≤ 1/4) {p : ℕ} (hp : p.Prime) :
    1 ≤ gyKernelBadFactor θ p := by
  have hr := gyKernelLocalRatio_pos θ hp
  have hr1 := gyKernelLocalRatio_lt_one (by linarith : θ < 1) hp
  exact (one_le_inv₀ (by linarith : 0 < 1-gyKernelLocalRatio θ p)).mpr (by linarith)

theorem gyKernel_good_local_excess_bound {θ : ℝ} (hθ : θ ≤ 1/4) {p : ℕ} (hp : p.Prime) :
    (1/((p : ℝ)-1))*gyKernelLocalRatio θ p/(1-gyKernelLocalRatio θ p) ≤
      gyMomentMajorant p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : 0 < (p : ℝ)-1 := by linarith
  have hscale : 1/((p : ℝ)-1) ≤ 2/(p : ℝ) := by
    apply (div_le_div_iff₀ hp1 hp0).mpr
    nlinarith
  have hr := gyKernelLocalRatio_pos θ hp
  have hru := gyKernelLocalRatio_le_uniform hθ hp
  have hden : 0 < 1-gyQuarterRatio := sub_pos.mpr gyQuarterRatio_lt_one
  have hden' : 0 < 1-gyKernelLocalRatio θ p := lt_of_lt_of_le hden (by linarith)
  calc
    _ ≤ ((2/(p : ℝ))*(p : ℝ)^(-(3 : ℝ)/4))/(1-gyQuarterRatio) := by
      apply div_le_div₀ (show 0 ≤ (2/(p : ℝ))*(p : ℝ)^(-(3 : ℝ)/4) by positivity)
      · exact mul_le_mul hscale (gyKernelLocalRatio_le_quarter hθ hp) hr.le (by positivity)
      · exact hden
      · linarith
    _ = gyMomentMajorant p := by
      unfold gyMomentMajorant gyMomentMajorantConstant
      rw [div_eq_mul_inv (2 : ℝ) (p : ℝ),← Real.rpow_neg_one]
      have he : (p : ℝ)^(-1 : ℝ)*(p : ℝ)^(-(3 : ℝ)/4) = (p : ℝ)^(-(7 : ℝ)/4) := by
        rw [← Real.rpow_add hp0]
        norm_num
      calc
        2*(p : ℝ)^(-1 : ℝ)*(p : ℝ)^(-(3 : ℝ)/4)/(1-gyQuarterRatio) =
            2*((p : ℝ)^(-1 : ℝ)*(p : ℝ)^(-(3 : ℝ)/4))/(1-gyQuarterRatio) := by ring
        _ = _ := by rw [he]; ring

theorem gyKernel_local_sum_bound (N : ℕ) {θ : ℝ} (hθ : θ ≤ 1/4) {p : ℕ} (hp : p.Prime) :
    (∑' e : ℕ, gyKernelMoment N θ (p^e)) ≤
      (1+gyMomentMajorant p)*(if p ∣ N then gyKernelBadFactor θ p else 1) := by
  rw [(gyKernelMoment_local_hasSum N hp (by linarith : θ < 1)).tsum_eq]
  by_cases hpN : p ∣ N
  · simp only [gyKernelLocalScale,hpN,↓reduceIte,one_mul]
    have he : 1+gyKernelLocalRatio θ p/(1-gyKernelLocalRatio θ p) = gyKernelBadFactor θ p := by
      unfold gyKernelBadFactor
      have hh := gyKernelLocalRatio_lt_one (by linarith : θ < 1) hp
      field_simp
      ring
    rw [he]
    exact le_mul_of_one_le_left (zero_le_one.trans (gyKernelBadFactor_ge_one hθ hp))
      (by linarith [gyMomentMajorant_nonneg p])
  · simp only [gyKernelLocalScale,hpN,↓reduceIte,mul_one]
    linarith [gyKernel_good_local_excess_bound hθ hp]

theorem gyKernelMoment_summable_bound (N : ℕ) (hN : N ≠ 0) {θ : ℝ} (hθ : θ ≤ 1/4) :
    Summable (gyKernelMoment N θ) ∧
      (∑' n : ℕ, gyKernelMoment N θ n) ≤
        Real.exp (∑' n : ℕ, gyMomentMajorant n)*gyKernelBadProduct N θ := by
  apply multiplicative_summable_of_local_products_bounded
    (gyKernelMoment_zero N θ) (gyKernelMoment_one N θ) (gyKernelMoment_mul θ)
    (fun n => gyKernelMoment_nonneg N n θ)
    (fun hp => (gyKernelMoment_local_hasSum N hp (by linarith : θ < 1)).summable.norm)
  intro M
  exact prime_finite_local_product_bound hN gyMomentMajorant_summable gyMomentMajorant_nonneg
    (fun p hp => gyKernelBadFactor_ge_one hθ hp)
    (fun p hp => tsum_nonneg (fun e => gyKernelMoment_nonneg N (p^e) θ))
    (fun p hp => gyKernel_local_sum_bound N hθ hp) M.primesBelow
    (fun p hp => Nat.prime_of_mem_primesBelow hp)

end GoldbachChowla
