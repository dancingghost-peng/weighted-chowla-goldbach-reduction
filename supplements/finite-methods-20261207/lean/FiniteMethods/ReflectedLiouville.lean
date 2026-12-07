import Mathlib.Tactic
import FiniteMethods.FiniteFourier
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

open scoped BigOperators
open ArithmeticFunction

namespace ReflectedLiouville

/-- Reweighting the original nonnegative source on its original domain. -/
noncomputable def reweight (w : ℕ → ℝ) (N : ℕ) (sgn : ℝ) (m : ℕ) : ℝ :=
  w m * (1 + sgn * ((liouville (N - m) : ℤ) : ℝ))

theorem reweight_difference (S : Finset ℕ) (w : ℕ → ℝ) (N : ℕ) (sgn : ℝ) :
    (∑ m ∈ S, reweight w N sgn m) - (∑ m ∈ S, w m) =
      sgn * ∑ m ∈ S, w m * ((liouville (N - m) : ℤ) : ℝ) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  unfold reweight
  ring

theorem reweight_plus_eq_zero (w : ℕ → ℝ) (N m : ℕ) (h : m < N)
    (hodd : Odd (cardFactors (N - m))) : reweight w N 1 m = 0 := by
  have hliouville : liouville (N - m) = -1 := by
    rw [liouville_apply (Nat.sub_ne_zero_of_lt h), hodd.neg_one_pow]
  simp [reweight, hliouville]

theorem reweight_preserves_nonneg (w : ℕ → ℝ) (N m : ℕ) (sgn : ℝ)
    (hw : 0 ≤ w m) (hm : m < N) (hs : |sgn| ≤ 1) : 0 ≤ reweight w N sgn m := by
  rw [reweight, liouville_apply (Nat.sub_ne_zero_of_lt hm), Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  apply mul_nonneg hw
  have hl : |sgn * (-1 : ℝ) ^ cardFactors (N - m)| ≤ 1 := by
    simpa [abs_mul, abs_pow] using hs
  linarith [(abs_le.mp hl).1]

/-- Squared triangle inequality, in the normalization used for a block cover. -/
theorem block_bound {ι : Type*} (S : Finset ι) (u : ι → ℂ) :
    ‖∑ j ∈ S, u j‖ ^ 2 ≤ (S.card : ℝ) * ∑ j ∈ S, ‖u j‖ ^ 2 := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ : ι => (1 : ℝ)) (fun j => ‖u j‖)
  have hn := norm_sum_le S u
  calc
    _ ≤ (∑ j ∈ S, ‖u j‖) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ ≤ _ := by simpa using hh

/-- The blocks chosen for each target may vary with the target. -/
theorem maximal_block_L2 {ι τ : Type*} (targets : Finset τ) (blocks : Finset ι)
    (cover : τ → Finset ι) (y : τ → ℂ) (A : ι → τ → ℂ) (depth : ℕ)
    (hsub : ∀ t ∈ targets, cover t ⊆ blocks)
    (hlen : ∀ t ∈ targets, (cover t).card ≤ depth)
    (hy : ∀ t ∈ targets, y t = ∑ j ∈ cover t, A j t)
    (e : ι → ℝ) (he : ∀ j ∈ blocks, (∑ t ∈ targets, ‖A j t‖ ^ 2) ≤ e j) :
    (∑ t ∈ targets, ‖y t‖ ^ 2) ≤ (depth : ℝ) * ∑ j ∈ blocks, e j := by
  calc
    _ ≤ ∑ t ∈ targets, (depth : ℝ) * ∑ j ∈ blocks, ‖A j t‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro t ht
      rw [hy t ht]
      refine (block_bound _ _).trans (mul_le_mul ?_ ?_ ?_ ?_)
      · exact_mod_cast hlen t ht
      · exact Finset.sum_le_sum_of_subset_of_nonneg (hsub t ht) (fun j _ _ => sq_nonneg _)
      · exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      · positivity
    _ = (depth : ℝ) * ∑ j ∈ blocks, ∑ t ∈ targets, ‖A j t‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum he) (Nat.cast_nonneg depth)

theorem exceptional_count {τ : Type*} [DecidableEq τ] (targets : Finset τ)
    (s : τ → ℝ) (Δ : ℝ) (hΔ : 0 < Δ) (cut : Finset τ)
    (hcut : cut ⊆ targets) (h : ∀ t ∈ cut, Δ ≤ s t) :
    (cut.card : ℝ) ≤ (∑ t ∈ targets, s t ^ 2) / Δ ^ 2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hΔ)).2
  calc
    _ = ∑ _t ∈ cut, Δ ^ 2 := by simp
    _ ≤ ∑ t ∈ cut, s t ^ 2 := by
      exact Finset.sum_le_sum (fun t ht => pow_le_pow_left₀ hΔ.le (h t ht) 2)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hcut (fun _ _ _ => sq_nonneg _)


theorem convolution_block_energy {M : ℕ} [NeZero M] {ι : Type*}
    (targets : Finset (ZMod M)) (blocks : Finset ι) (cover : ZMod M → Finset ι)
    (f : ι → ZMod M → ℂ) (g y : ZMod M → ℂ) (depth : ℕ) (B : ℝ)
    (hsub : ∀ t ∈ targets, cover t ⊆ blocks)
    (hlen : ∀ t ∈ targets, (cover t).card ≤ depth)
    (hy : ∀ t ∈ targets, y t = ∑ j ∈ cover t, cyclicConv (f j) g t)
    (hhat : ∀ k, ‖ZMod.dft g k‖ ≤ B) :
    (∑ t ∈ targets, ‖y t‖ ^ 2) ≤
      (depth : ℝ) * B ^ 2 * ∑ j ∈ blocks, ∑ x, ‖f j x‖ ^ 2 := by
  have he (j : ι) (_ : j ∈ blocks) :
      (∑ t ∈ targets, ‖cyclicConv (f j) g t‖ ^ 2) ≤
        B ^ 2 * ∑ x, ‖f j x‖ ^ 2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ targets) ?_).trans
      (convolution_energy (f j) g B hhat)
    intro t _ _
    exact sq_nonneg _
  have ht := maximal_block_L2 targets blocks cover y
    (fun j => cyclicConv (f j) g) depth hsub hlen hy _ he
  rwa [← Finset.mul_sum, ← mul_assoc] at ht

end ReflectedLiouville

