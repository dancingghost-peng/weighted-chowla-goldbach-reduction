import GoldbachChowla.Analytic.GYKernelEstimates
import GoldbachChowla.Analytic.GYKernelTotal

/-! Actual infinite tails of the absolutely summable correction kernel. -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped BigOperators

namespace GoldbachChowla

theorem gyKernel_pointwise_tail_le (N n : ℕ) {Y : ℝ} (hY : 0 < Y) (hn : Y ≤ (n : ℝ)) :
    |gyConvolutionKernel N n| ≤ Y^(-(1 : ℝ)/4)*gyKernelMoment N (1/4) n := by
  have hy : Y^((1 : ℝ)/4) ≤ (n : ℝ)^((1 : ℝ)/4) :=
    Real.rpow_le_rpow hY.le hn (by norm_num)
  have he : Y^(-(1 : ℝ)/4)*Y^((1 : ℝ)/4) = 1 := by
    rw [← Real.rpow_add hY]
    norm_num
  have hh := mul_le_mul_of_nonneg_left hy
    (mul_nonneg (Real.rpow_nonneg hY.le (-(1 : ℝ)/4)) (abs_nonneg (gyConvolutionKernel N n)))
  calc
    _ = (Y^(-(1 : ℝ)/4)*Y^((1 : ℝ)/4)) * |gyConvolutionKernel N n| := by rw [he]; ring
    _ = (Y^(-(1 : ℝ)/4) * |gyConvolutionKernel N n|)*Y^((1 : ℝ)/4) := by ring
    _ ≤ (Y^(-(1 : ℝ)/4) * |gyConvolutionKernel N n|)*(n : ℝ)^((1 : ℝ)/4) := hh
    _ = _ := by unfold gyKernelMoment; ring

theorem gyKernel_prefix_tail_le (N : ℕ) (hN : N ≠ 0) {x : ℝ} (hx : 0 < x) :
    |(∑' n : ℕ, gyConvolutionKernel N n)-
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, gyConvolutionKernel N n)| ≤
      x^(-(1 : ℝ)/4)*(∑' n : ℕ, gyKernelMoment N (1/4) n) := by
  let s := Finset.Icc 1 ⌊x⌋₊
  let T := {n : ℕ // n ∉ s}
  have hnorm := gyConvolutionKernel_norm_summable N hN
  have hsum : Summable (fun n : ℕ => gyConvolutionKernel N n) := hnorm.of_norm
  have habs : Summable (fun n : ℕ => |gyConvolutionKernel N n|) := by
    simpa only [Real.norm_eq_abs] using hnorm
  have hm := (gyKernelMoment_summable_bound N hN (le_rfl : (1 : ℝ)/4 ≤ 1/4)).1
  have hp : ∀ n : T, |gyConvolutionKernel N n.val| ≤
      x^(-(1 : ℝ)/4)*gyKernelMoment N (1/4) n.val := by
    intro n
    by_cases hn0 : n.val = 0
    · simp [hn0]
    · apply gyKernel_pointwise_tail_le N n.val hx
      by_contra h
      have hnle : (n.val : ℝ) ≤ x := le_of_not_ge h
      exact n.property (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0,Nat.le_floor hnle⟩)
  have hcomp : (∑' n : T, gyKernelMoment N (1/4) n.val) ≤
      ∑' n : ℕ, gyKernelMoment N (1/4) n := by
    exact Summable.tsum_le_tsum_of_inj (fun n : T => n.val) Subtype.val_injective
      (fun n _ => gyKernelMoment_nonneg N n (1/4)) (fun _ => le_rfl) (hm.subtype _) hm
  have he : (∑' n : ℕ, gyConvolutionKernel N n)-(∑ n ∈ s, gyConvolutionKernel N n) =
      ∑' n : T, gyConvolutionKernel N n.val := by
    have hh := hsum.sum_add_tsum_subtype_compl s
    change (∑ n ∈ s, gyConvolutionKernel N n)+
      (∑' n : T, gyConvolutionKernel N n.val) = (∑' n : ℕ, gyConvolutionKernel N n) at hh
    linarith
  change |(∑' n : ℕ, gyConvolutionKernel N n)-(∑ n ∈ s, gyConvolutionKernel N n)| ≤ _
  rw [he]
  calc
    _ ≤ ∑' n : T, |gyConvolutionKernel N n.val| := by
      simpa only [Real.norm_eq_abs,Function.comp_def] using norm_tsum_le_tsum_norm ((hsum.subtype _).norm)
    _ ≤ ∑' n : T, x^(-(1 : ℝ)/4)*gyKernelMoment N (1/4) n.val :=
      Summable.tsum_le_tsum hp (habs.subtype _) ((hm.subtype _).mul_left _)
    _ = x^(-(1 : ℝ)/4)*(∑' n : T, gyKernelMoment N (1/4) n.val) := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hcomp (Real.rpow_nonneg hx.le _)

theorem gyKernel_prefix_sub_singularSeries_le (N : ℕ) (hN : N ≠ 0) (heven : Even N)
    {x : ℝ} (hx : 0 < x) :
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, gyConvolutionKernel N n)-singularSeries N| ≤
      x^(-(1 : ℝ)/4)*(∑' n : ℕ, gyKernelMoment N (1/4) n) := by
  simpa only [gyConvolutionKernel_tsum N hN heven,abs_sub_comm] using gyKernel_prefix_tail_le N hN hx

end GoldbachChowla
