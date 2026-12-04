import GoldbachChowla.Analytic.GYKernelPrimePowers
import GoldbachChowla.Analytic.MultiplicativeSummability
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries

/-! Actual nonnegative absolute moments of the GY correction kernel. -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped BigOperators Topology

namespace GoldbachChowla

def gyKernelMoment (N : ℕ) (θ : ℝ) (n : ℕ) : ℝ :=
  |gyConvolutionKernel N n| * (n : ℝ)^θ

def gyKernelLocalRatio (θ : ℝ) (p : ℕ) : ℝ := (p : ℝ)^(θ-1)

def gyKernelLocalScale (N p : ℕ) : ℝ := if p ∣ N then 1 else 1/((p : ℝ)-1)

@[simp] theorem gyKernelMoment_zero (N : ℕ) (θ : ℝ) : gyKernelMoment N θ 0 = 0 := by
  simp [gyKernelMoment]

@[simp] theorem gyKernelMoment_one (N : ℕ) (θ : ℝ) : gyKernelMoment N θ 1 = 1 := by
  simp [gyKernelMoment]

theorem gyKernelMoment_nonneg (N n : ℕ) (θ : ℝ) : 0 ≤ gyKernelMoment N θ n := by
  exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem gyKernelMoment_mul {N m n : ℕ} (θ : ℝ) (hmn : m.Coprime n) :
    gyKernelMoment N θ (m*n) = gyKernelMoment N θ m*gyKernelMoment N θ n := by
  unfold gyKernelMoment
  rw [(gyConvolutionKernel_isMultiplicative N).map_mul_of_coprime hmn,abs_mul,
    Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring

theorem gyKernelMoment_prime_pow_succ (N p k : ℕ) (hp : p.Prime) (θ : ℝ) :
    gyKernelMoment N θ (p^(k+1)) =
      gyKernelLocalScale N p*(gyKernelLocalRatio θ p)^(k+1) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (0 : ℝ) < (p : ℝ)-1 := by
    have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  have hrpow : ((p : ℝ)^(θ-1))^(k+1) =
      ((p : ℝ)^(k+1))^θ/(p : ℝ)^(k+1) := by
    rw [← Real.rpow_mul_natCast hp0.le, mul_comm (θ-1),
      show ((k+1 : ℕ) : ℝ)*(θ-1) = ((k+1 : ℕ) : ℝ)*θ-((k+1 : ℕ) : ℝ) by ring,
      Real.rpow_sub hp0,Real.rpow_natCast_mul hp0.le,Real.rpow_natCast]
  unfold gyKernelMoment gyKernelLocalScale gyKernelLocalRatio
  rw [gyConvolutionKernel_prime_pow_succ N p k hp,Nat.cast_pow]
  by_cases hpN : p ∣ N
  · simp only [hpN,↓reduceIte,abs_div,abs_one,abs_of_pos (pow_pos hp0 _),one_mul]
    rw [hrpow]
    ring
  · simp only [hpN,↓reduceIte,abs_div,abs_neg,abs_one,
      abs_of_pos (mul_pos hp1 (pow_pos hp0 _))]
    rw [hrpow]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

theorem gyKernelLocalRatio_pos (θ : ℝ) {p : ℕ} (hp : p.Prime) :
    0 < gyKernelLocalRatio θ p :=
  Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _

theorem gyKernelLocalRatio_lt_one {θ : ℝ} (hθ : θ < 1) {p : ℕ} (hp : p.Prime) :
    gyKernelLocalRatio θ p < 1 := by
  apply Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt)
  linarith

theorem gyKernelLocalScale_pos (N : ℕ) {p : ℕ} (hp : p.Prime) :
    0 < gyKernelLocalScale N p := by
  unfold gyKernelLocalScale
  split_ifs
  · norm_num
  · have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    positivity

theorem gyKernelMoment_local_hasSum (N : ℕ) {p : ℕ} (hp : p.Prime)
    {θ : ℝ} (hθ : θ < 1) :
    HasSum (fun k : ℕ => gyKernelMoment N θ (p^k))
      (1+gyKernelLocalScale N p*gyKernelLocalRatio θ p/(1-gyKernelLocalRatio θ p)) := by
  let r := gyKernelLocalRatio θ p
  have hr : |r| < 1 := by
    rw [abs_of_pos (gyKernelLocalRatio_pos θ hp)]
    exact gyKernelLocalRatio_lt_one hθ hp
  have hgeom : HasSum (fun k : ℕ => gyKernelLocalScale N p*r^(k+1))
      (gyKernelLocalScale N p*r/(1-r)) := by
    have h := (hasSum_geometric_of_abs_lt_one hr).mul_left (gyKernelLocalScale N p*r)
    convert h using 1
    · ext k
      rw [pow_succ]
      ring
    · simp only [div_eq_mul_inv]
  rw [← hasSum_nat_add_iff' 1]
  simpa only [Finset.sum_range_one,pow_zero,gyKernelMoment_one,add_sub_cancel_left,
    gyKernelMoment_prime_pow_succ N p _ hp θ] using hgeom

end GoldbachChowla
