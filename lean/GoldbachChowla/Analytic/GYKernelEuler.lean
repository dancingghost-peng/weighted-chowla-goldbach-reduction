import GoldbachChowla.Analytic.GYKernelSummability
import GoldbachChowla.Analytic.WheelLocal

/-! The genuine Euler product of the actual signed correction kernel.
Its prime factors are exactly the already-used wheelPrimeFactor. -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped BigOperators

namespace GoldbachChowla

def gySignedLocalScale (N p : ℕ) : ℝ := if p ∣ N then 1 else -1/((p : ℝ)-1)

theorem gyConvolutionKernel_prime_pow_geometric (N p k : ℕ) (hp : p.Prime) :
    gyConvolutionKernel N (p^(k+1)) = gySignedLocalScale N p*((p : ℝ)⁻¹)^(k+1) := by
  rw [gyConvolutionKernel_prime_pow_succ N p k hp]
  unfold gySignedLocalScale
  by_cases hpN : p ∣ N <;>
    simp only [hpN,↓reduceIte,one_mul,div_eq_mul_inv,mul_inv_rev,inv_pow]
  ring

theorem gyConvolutionKernel_local_hasSum (N : ℕ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => gyConvolutionKernel N (p^k)) (wheelPrimeFactor N p) := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hr : |(p : ℝ)⁻¹| < 1 := by
    rw [abs_of_pos (by positivity : 0 < (p : ℝ)⁻¹)]
    exact inv_lt_one_of_one_lt₀ hpR
  have hgeom : HasSum (fun k : ℕ => gySignedLocalScale N p*((p : ℝ)⁻¹)^(k+1))
      (gySignedLocalScale N p*(p : ℝ)⁻¹/(1-(p : ℝ)⁻¹)) := by
    have h := (hasSum_geometric_of_abs_lt_one hr).mul_left (gySignedLocalScale N p*(p : ℝ)⁻¹)
    convert h using 1
    · ext k
      rw [pow_succ]
      ring
    · simp only [div_eq_mul_inv]
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one,pow_zero,gyConvolutionKernel_one]
  have he : wheelPrimeFactor N p-1 = gySignedLocalScale N p*(p : ℝ)⁻¹/(1-(p : ℝ)⁻¹) := by
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ)-1 ≠ 0 := by linarith
    unfold wheelPrimeFactor gySignedLocalScale
    split_ifs <;> field_simp <;> ring
  rw [he]
  simpa only [gyConvolutionKernel_prime_pow_geometric N p _ hp] using hgeom

theorem gyConvolutionKernel_norm_summable (N : ℕ) (hN : N ≠ 0) :
    Summable (fun n : ℕ => ‖gyConvolutionKernel N n‖) := by
  have h := (gyKernelMoment_summable_bound N hN (by norm_num : (0 : ℝ) ≤ 1/4)).1
  change Summable (fun n : ℕ => |gyConvolutionKernel N n| * (n : ℝ)^(0 : ℝ)) at h
  simpa only [Real.rpow_zero,mul_one,Real.norm_eq_abs] using h

theorem gyConvolutionKernel_eulerProduct (N : ℕ) (hN : N ≠ 0) :
    HasProd (fun p : Nat.Primes => wheelPrimeFactor N p.val)
      (∑' n : ℕ, gyConvolutionKernel N n) := by
  have h := (gyConvolutionKernel_isMultiplicative N).eulerProduct_hasProd
    (gyConvolutionKernel_norm_summable N hN)
  convert h using 1
  ext p
  exact (gyConvolutionKernel_local_hasSum N p.property).tsum_eq.symm

end GoldbachChowla
