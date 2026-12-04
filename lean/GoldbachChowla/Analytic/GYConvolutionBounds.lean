import GoldbachChowla.Analytic.GYPartialConvolution
import GoldbachChowla.Analytic.GYKernelTail

/-! Finite head/tail bounds for the actual GY convolution. These elementary
intermediate inequalities are instantiated with the proved Moebius baselines. -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped BigOperators

namespace GoldbachChowla

theorem abs_weighted_sum_le (h g : ℕ → ℝ) (s : Finset ℕ) {E : ℝ}
    (hb : ∀ n ∈ s, |g n| ≤ E) :
    |∑ n ∈ s, h n*g n| ≤ E*(∑ n ∈ s, |h n|) := by
  calc
    _ ≤ ∑ n ∈ s, |h n*g n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ s, |h n| * E := by
      apply Finset.sum_le_sum
      intro n hn
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb n hn) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

theorem gyKernel_weighted_head_tail_bound (N : ℕ) (hN : N ≠ 0)
    (s : Finset ℕ) (g : ℕ → ℝ) {D E B : ℝ}
    (hD : 0 < D) (hE : 0 ≤ E) (hB : 0 ≤ B)
    (hhead : ∀ d ∈ s, (d : ℝ) ≤ D → |g d| ≤ E)
    (hall : ∀ d ∈ s, |g d| ≤ B) :
    |∑ d ∈ s, gyConvolutionKernel N d*g d| ≤
      E*(∑' d : ℕ, |gyConvolutionKernel N d|)+
      B*D^(-(1 : ℝ)/4)*(∑' d : ℕ, gyKernelMoment N (1/4) d) := by
  classical
  let H := s.filter (fun d : ℕ => (d : ℝ) ≤ D)
  let T := s.filter (fun d : ℕ => ¬(d : ℝ) ≤ D)
  have he : (∑ d ∈ s, gyConvolutionKernel N d*g d) =
      (∑ d ∈ H, gyConvolutionKernel N d*g d)+(∑ d ∈ T, gyConvolutionKernel N d*g d) :=
    (Finset.sum_filter_add_sum_filter_not s (fun d : ℕ => (d : ℝ) ≤ D) _).symm
  have hhead' : |∑ d ∈ H, gyConvolutionKernel N d*g d| ≤ E*(∑ d ∈ H, |gyConvolutionKernel N d|) := by
    apply abs_weighted_sum_le
    intro d hd
    exact hhead d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2
  have htail' : |∑ d ∈ T, gyConvolutionKernel N d*g d| ≤ B*(∑ d ∈ T, |gyConvolutionKernel N d|) := by
    apply abs_weighted_sum_le
    intro d hd
    exact hall d (Finset.mem_filter.mp hd).1
  have habs := (gyConvolutionKernel_norm_summable N hN)
  have hheadsum : (∑ d ∈ H, |gyConvolutionKernel N d|) ≤ ∑' d : ℕ, |gyConvolutionKernel N d| := by
    apply Summable.sum_le_tsum H (fun d _ => abs_nonneg _)
    simpa only [Real.norm_eq_abs] using habs
  have htail := gyKernel_finite_tail_le_moment N hN hD T (by
    intro d hd
    exact (lt_of_not_ge (Finset.mem_filter.mp hd).2).le)
  rw [he]
  calc
    _ ≤ |∑ d ∈ H, gyConvolutionKernel N d*g d|+|∑ d ∈ T, gyConvolutionKernel N d*g d| := abs_add_le _ _
    _ ≤ E*(∑ d ∈ H, |gyConvolutionKernel N d|)+B*(∑ d ∈ T, |gyConvolutionKernel N d|) := add_le_add hhead' htail'
    _ ≤ E*(∑' d : ℕ, |gyConvolutionKernel N d|)+
        B*(D^(-(1 : ℝ)/4)*(∑' d : ℕ, gyKernelMoment N (1/4) d)) :=
      add_le_add (mul_le_mul_of_nonneg_left hheadsum hE) (mul_le_mul_of_nonneg_left htail hB)
    _ = _ := by ring

theorem gyMassPartialReal_error_of_baseline_bounds (N : ℕ) (hN : N ≠ 0)
    {x D E B : ℝ} (hx : 0 < x) (hD : 0 < D) (hE : 0 ≤ E) (hB : 0 ≤ B)
    (hhead : ∀ d ∈ Finset.Icc 1 ⌊x⌋₊, (d : ℝ) ≤ D → |gyMuMassBaselineReal (x/(d : ℝ))| ≤ E)
    (hall : ∀ d ∈ Finset.Icc 1 ⌊x⌋₊, |gyMuMassBaselineReal (x/(d : ℝ))| ≤ B) :
    |gyMassPartialReal x N| ≤ E*(∑' d : ℕ, |gyConvolutionKernel N d|)+
      B*D^(-(1 : ℝ)/4)*(∑' d : ℕ, gyKernelMoment N (1/4) d) := by
  rw [gyMassPartialReal_convolution N hx]
  exact gyKernel_weighted_head_tail_bound N hN _ _ hD hE hB hhead hall

theorem gyLogPartialReal_error_of_baseline_bounds (N : ℕ) (hN : N ≠ 0) (heven : Even N)
    {x D E B : ℝ} (hx : 0 < x) (hD : 0 < D) (hE : 0 ≤ E) (hB : 0 ≤ B)
    (hhead : ∀ d ∈ Finset.Icc 1 ⌊x⌋₊, (d : ℝ) ≤ D → |gyMuLogBaselineReal (x/(d : ℝ))-1| ≤ E)
    (hall : ∀ d ∈ Finset.Icc 1 ⌊x⌋₊, |gyMuLogBaselineReal (x/(d : ℝ))-1| ≤ B) :
    |gyLogPartialReal x N-singularSeries N| ≤ E*(∑' d : ℕ, |gyConvolutionKernel N d|)+
      B*D^(-(1 : ℝ)/4)*(∑' d : ℕ, gyKernelMoment N (1/4) d)+
      x^(-(1 : ℝ)/4)*(∑' d : ℕ, gyKernelMoment N (1/4) d) := by
  have hb := gyKernel_weighted_head_tail_bound N hN (Finset.Icc 1 ⌊x⌋₊)
    (fun d => gyMuLogBaselineReal (x/(d : ℝ))-1) hD hE hB hhead hall
  have ht := gyKernel_prefix_sub_singularSeries_le N hN heven hx
  have he : gyLogPartialReal x N-singularSeries N =
      (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, gyConvolutionKernel N d*(gyMuLogBaselineReal (x/(d : ℝ))-1))+
      ((∑ d ∈ Finset.Icc 1 ⌊x⌋₊, gyConvolutionKernel N d)-singularSeries N) := by
    rw [gyLogPartialReal_convolution N hx]
    simp_rw [mul_sub,mul_one]
    rw [Finset.sum_sub_distrib]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hb ht)

end GoldbachChowla
