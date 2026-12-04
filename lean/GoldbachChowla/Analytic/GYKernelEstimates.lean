import GoldbachChowla.Analytic.GYKernelUniform

/-! Actual global absolute-mass and quarter-moment estimates for h_N. -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped BigOperators

namespace GoldbachChowla

theorem gyKernel_l1_log_bound :
    ∃ C > 0, ∀ N : ℕ, N ≠ 0 →
      Summable (fun n : ℕ => |gyConvolutionKernel N n|) ∧
      (∑' n : ℕ, |gyConvolutionKernel N n|) ≤ C*(1+Real.log N)^2 := by
  refine ⟨Real.exp (∑' n : ℕ, gyMomentMajorant n),Real.exp_pos _,?_⟩
  intro N hN
  obtain ⟨hs,hb⟩ := gyKernelMoment_summable_bound N hN (by norm_num : (0 : ℝ) ≤ 1/4)
  change Summable (fun n : ℕ => |gyConvolutionKernel N n| * (n : ℝ)^(0 : ℝ)) at hs
  change (∑' n : ℕ, |gyConvolutionKernel N n| * (n : ℝ)^(0 : ℝ)) ≤ _ at hb
  simp only [Real.rpow_zero,mul_one] at hs hb
  exact ⟨hs,hb.trans (mul_le_mul_of_nonneg_left (gyKernelBadProduct_zero_bound N hN) (Real.exp_pos _).le)⟩

theorem gyKernel_quarter_moment_bound {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ N : ℕ, N ≠ 0 →
      Summable (gyKernelMoment N (1/4)) ∧
      (∑' n : ℕ, gyKernelMoment N (1/4) n) ≤ C*(N : ℝ)^η := by
  obtain ⟨C,hC,hbound⟩ := gyKernelBadProduct_rpow_bound hη
  refine ⟨Real.exp (∑' n : ℕ, gyMomentMajorant n)*C,mul_pos (Real.exp_pos _) hC,?_⟩
  intro N hN
  obtain ⟨hs,hb⟩ := gyKernelMoment_summable_bound N hN (le_rfl : (1 : ℝ)/4 ≤ 1/4)
  refine ⟨hs,?_⟩
  calc
    _ ≤ Real.exp (∑' n : ℕ, gyMomentMajorant n)*gyKernelBadProduct N (1/4) := hb
    _ ≤ Real.exp (∑' n : ℕ, gyMomentMajorant n)*(C*(N : ℝ)^η) :=
      mul_le_mul_of_nonneg_left (hbound N hN (1/4) le_rfl) (Real.exp_pos _).le
    _ = _ := by ring

theorem gyKernel_finite_tail_le_moment (N : ℕ) (hN : N ≠ 0)
    {Y : ℝ} (hY : 0 < Y) (s : Finset ℕ) (hs : ∀ n ∈ s, Y ≤ (n : ℝ)) :
    (∑ n ∈ s, |gyConvolutionKernel N n|) ≤
      Y^(-(1 : ℝ)/4)*(∑' n : ℕ, gyKernelMoment N (1/4) n) := by
  have hsum := (gyKernelMoment_summable_bound N hN (le_rfl : (1 : ℝ)/4 ≤ 1/4)).1
  have hpoint : ∀ n ∈ s, |gyConvolutionKernel N n| ≤
      Y^(-(1 : ℝ)/4)*gyKernelMoment N (1/4) n := by
    intro n hn
    have hy : Y^((1 : ℝ)/4) ≤ (n : ℝ)^((1 : ℝ)/4) :=
      Real.rpow_le_rpow hY.le (hs n hn) (by norm_num)
    have he : Y^(-(1 : ℝ)/4)*Y^((1 : ℝ)/4) = 1 := by
      rw [← Real.rpow_add hY]
      norm_num
    have hh := mul_le_mul_of_nonneg_left hy
      (mul_nonneg (Real.rpow_nonneg hY.le (-(1 : ℝ)/4)) (abs_nonneg (gyConvolutionKernel N n)))
    calc
      _ = (Y^(-(1 : ℝ)/4)*Y^((1 : ℝ)/4))*|gyConvolutionKernel N n| := by rw [he]; ring
      _ = (Y^(-(1 : ℝ)/4)*|gyConvolutionKernel N n|)*Y^((1 : ℝ)/4) := by ring
      _ ≤ (Y^(-(1 : ℝ)/4)*|gyConvolutionKernel N n|)*(n : ℝ)^((1 : ℝ)/4) := hh
      _ = _ := by unfold gyKernelMoment; ring
  calc
    _ ≤ ∑ n ∈ s, Y^(-(1 : ℝ)/4)*gyKernelMoment N (1/4) n := Finset.sum_le_sum hpoint
    _ = Y^(-(1 : ℝ)/4)*(∑ n ∈ s, gyKernelMoment N (1/4) n) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Summable.sum_le_tsum s (fun n _ => gyKernelMoment_nonneg N n (1/4)) hsum)
      (Real.rpow_nonneg hY.le _)

end GoldbachChowla
