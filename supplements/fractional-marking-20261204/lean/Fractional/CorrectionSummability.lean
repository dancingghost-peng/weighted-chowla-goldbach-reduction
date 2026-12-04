import Fractional.EulerCorrection
import GoldbachChowla.Analytic.NonnegativeEulerProducts
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! Absolute summability of the literal two-root correction, with its
finite bad-prime product displayed. No summability hypothesis is used.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.PublicSupplement.Fractional

def twoRootLocalAbsoluteSum (N p : ℕ) : ℝ :=
  1+|twoRootEulerC1 N p|+|twoRootEulerC2 N p|+|twoRootEulerC3 N p|

theorem one_le_twoRootLocalAbsoluteSum (N p : ℕ) :
    1 ≤ twoRootLocalAbsoluteSum N p := by
  unfold twoRootLocalAbsoluteSum
  linarith [abs_nonneg (twoRootEulerC1 N p), abs_nonneg (twoRootEulerC2 N p),
    abs_nonneg (twoRootEulerC3 N p)]

theorem twoRootCorrection_local_hasSum (N : ℕ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun e : ℕ => twoRootCorrectionAF N (p^e)) (twoRootEulerConstant N p) := by
  have hs : HasSum (fun e : ℕ => twoRootCorrectionAF N (p^e))
      (∑ e ∈ Finset.range 4, twoRootCorrectionAF N (p^e)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro e he
    have he4 : 4 ≤ e := by simpa only [Finset.mem_range, not_lt] using he
    rw [show e=(e-4)+4 by omega]
    exact twoRootCorrectionAF_prime_pow_add_four N hp (e-4)
  have he : (∑ e ∈ Finset.range 4, twoRootCorrectionAF N (p^e)) =
      1+twoRootEulerC1 N p+twoRootEulerC2 N p+twoRootEulerC3 N p := by
    simp [Finset.sum_range_succ, twoRootCorrectionAF_prime N hp,
      twoRootCorrectionAF_prime_square N hp, twoRootCorrectionAF_prime_cube N hp]
  convert hs using 1
  rw [he]
  have hh := twoRootEuler_local_polynomial N p 1
  simpa [twoRootEulerConstant] using hh

theorem twoRootCorrection_absolute_local_hasSum (N : ℕ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun e : ℕ => |twoRootCorrectionAF N (p^e)|)
      (twoRootLocalAbsoluteSum N p) := by
  have hs : HasSum (fun e : ℕ => |twoRootCorrectionAF N (p^e)|)
      (∑ e ∈ Finset.range 4, |twoRootCorrectionAF N (p^e)|) := by
    apply hasSum_sum_of_ne_finset_zero
    intro e he
    have he4 : 4 ≤ e := by simpa only [Finset.mem_range, not_lt] using he
    rw [show e=(e-4)+4 by omega, twoRootCorrectionAF_prime_pow_add_four N hp]
    simp
  convert hs using 1
  simp [Finset.sum_range_succ, twoRootCorrectionAF_prime N hp,
    twoRootCorrectionAF_prime_square N hp, twoRootCorrectionAF_prime_cube N hp,
    twoRootLocalAbsoluteSum]

theorem twoRootLocalAbsoluteSum_good {N p : ℕ} (hN : Even N)
    (hp : p.Prime) (hd : ¬p ∣ N) :
    twoRootLocalAbsoluteSum N p ≤ 1+25/(p : ℝ)^2 := by
  have hp2 : p ≠ 2 := fun he => hd (he ▸ hN.two_dvd)
  have hgt : (3 : ℝ) ≤ p := by
    have hx : 3 ≤ p := by have hh := hp.two_le; omega
    exact_mod_cast hx
  have hp0 : (0 : ℝ) < p := by linarith
  have hp20 : 0 < (p : ℝ)-2 := by linarith
  obtain ⟨hc1,hc2,hc3⟩ := twoRootEuler_coefficients_of_not_dvd hN hd hp
  unfold twoRootLocalAbsoluteSum
  rw [hc1,hc2,hc3]
  have h3 : (0 : ℝ) < 3*(p : ℝ)+2 := by linarith
  simp only [abs_div, abs_mul, abs_pow, abs_neg, abs_of_pos hp0,
    abs_of_pos hp20, abs_of_pos h3, show |(4 : ℝ)|=4 by norm_num,
    show |(2 : ℝ)|=2 by norm_num]
  have he : 4/((p : ℝ)*((p : ℝ)-2))+
      (3*(p : ℝ)+2)/((p : ℝ)^2*((p : ℝ)-2))+
      2/((p : ℝ)^2*((p : ℝ)-2)) =
      ((7*(p : ℝ)+4)/((p : ℝ)-2))/(p : ℝ)^2 := by
    field_simp
    ring
  have hh : (7*(p : ℝ)+4)/((p : ℝ)-2) ≤ 25 := by
    apply (div_le_iff₀ hp20).mpr
    linarith
  have hh' := div_le_div_of_nonneg_right hh (sq_nonneg (p : ℝ))
  linarith [he]

def twoRootAbsoluteMajorant (n : ℕ) : ℝ := 25*(n : ℝ)^(-2 : ℝ)

theorem twoRootAbsoluteMajorant_nonneg (n : ℕ) : 0 ≤ twoRootAbsoluteMajorant n := by
  unfold twoRootAbsoluteMajorant
  positivity

theorem twoRootAbsoluteMajorant_summable : Summable twoRootAbsoluteMajorant :=
  (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).mul_left 25

theorem twoRootAbsoluteMajorant_eq (n : ℕ) :
    twoRootAbsoluteMajorant n = 25/(n : ℝ)^2 := by
  simp [twoRootAbsoluteMajorant, Real.rpow_neg_ofNat, zpow_neg, div_eq_mul_inv]

theorem twoRootCorrection_absolute_summable (N : ℕ) (hN0 : N ≠ 0) (hN : Even N) :
    Summable (fun n : ℕ => |twoRootCorrectionAF N n|) ∧
      (∑' n : ℕ, |twoRootCorrectionAF N n|) ≤
        Real.exp (∑' n : ℕ, twoRootAbsoluteMajorant n)*
          ∏ p ∈ N.primeFactors, twoRootLocalAbsoluteSum N p := by
  apply multiplicative_summable_of_local_products_bounded
    (by simp) (by simp)
    (fun hmn => by rw [(twoRootCorrectionAF_isMultiplicative N).map_mul_of_coprime hmn,
      abs_mul])
    (fun n => abs_nonneg _)
    (fun hp => by simpa [Real.norm_eq_abs] using
      (twoRootCorrection_absolute_local_hasSum N hp).summable.norm)
  intro M
  apply prime_finite_local_product_bound hN0 twoRootAbsoluteMajorant_summable
    twoRootAbsoluteMajorant_nonneg
    (fun p hp => one_le_twoRootLocalAbsoluteSum N p)
    (fun p hp => tsum_nonneg (fun e => abs_nonneg _))
    (s := M.primesBelow) (hs := fun p hp => Nat.prime_of_mem_primesBelow hp)
  intro p hp
  rw [(twoRootCorrection_absolute_local_hasSum N hp).tsum_eq]
  by_cases hd : p ∣ N
  · simp only [hd, ite_true]
    have hp0 := (one_le_twoRootLocalAbsoluteSum N p).trans' (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith [mul_nonneg (twoRootAbsoluteMajorant_nonneg p) hp0]
  · simp only [hd, ite_false, mul_one, twoRootAbsoluteMajorant_eq]
    exact twoRootLocalAbsoluteSum_good hN hp hd

theorem twoRootCorrection_hasSum (N : ℕ) (hN0 : N ≠ 0) (hN : Even N) :
    HasSum (fun n : ℕ => twoRootCorrectionAF N n) (singularSeries N)⁻¹ := by
  have habs := (twoRootCorrection_absolute_summable N hN0 hN).1
  have hnorm : Summable (fun n : ℕ => ‖twoRootCorrectionAF N n‖) := by
    simpa [Real.norm_eq_abs] using habs
  have hp : HasProd (fun p : Nat.Primes => twoRootEulerConstant N p.val)
      (∑' n : ℕ, twoRootCorrectionAF N n) := by
    have hh := (twoRootCorrectionAF_isMultiplicative N).eulerProduct_hasProd hnorm
    convert hh using 1
    ext p
    exact (twoRootCorrection_local_hasSum N p.property).tsum_eq.symm
  have he := hp.unique (twoRootEulerConstant_hasProd N hN0 hN)
  rw [← he]
  exact hnorm.of_norm.hasSum

end GoldbachChowla.PublicSupplement.Fractional
