import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped BigOperators ZMod

namespace ReflectedLiouville

variable {M : ℕ} [NeZero M]

/-- The convolution of the zero-padded sequences on a cyclic group. -/
noncomputable def cyclicConv (f g : ZMod M → ℂ) (x : ZMod M) : ℂ :=
  ∑ a : ZMod M, f a * g (x - a)

private theorem conj_character (a : ZMod M) :
    (starRingEnd ℂ) (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]

theorem dft_cyclicConv (f g : ZMod M → ℂ) (k : ZMod M) :
    𝓕 (cyclicConv f g) k = 𝓕 f k * 𝓕 g k := by
  simp only [ZMod.dft_apply, smul_eq_mul, cyclicConv, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun x => ?_
  change ZMod.stdAddChar (-(x * k)) * (f a * g (x - a)) =
    ZMod.stdAddChar (-(a * k)) * f a *
      (ZMod.stdAddChar (-((x - a) * k)) * g (x - a))
  rw [show -(x * k) = -(a * k) + -((x - a) * k) by ring, AddChar.map_add_eq_mul]
  ring

private theorem dft_pairing (f g : ZMod M → ℂ) :
    (∑ k, 𝓕 f k * g k) = ∑ j, f j * 𝓕 g j := by
  simp only [ZMod.dft_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm k j]
  ring

private theorem dft_conj (f : ZMod M → ℂ) (k : ZMod M) :
    𝓕 (fun j ↦ (starRingEnd ℂ) (f j)) k = (starRingEnd ℂ) (𝓕 f (-k)) := by
  simp only [ZMod.dft_apply, smul_eq_mul, map_sum, map_mul, mul_neg, neg_neg, conj_character]

/-- Parseval for the actual mathlib transform, with counting normalization. -/
theorem finite_parseval (f : ZMod M → ℂ) :
    (∑ k, ‖𝓕 f k‖ ^ 2) = (M : ℝ) * ∑ j, ‖f j‖ ^ 2 := by
  have h := dft_pairing f (fun k ↦ (starRingEnd ℂ) (𝓕 f k))
  simp only [Complex.mul_conj', dft_conj, ZMod.dft_dft, neg_neg, smul_eq_mul,
    map_mul, map_natCast] at h
  have h' :
      (∑ k, (↑(‖𝓕 f k‖ ^ 2) : ℂ)) =
        (M : ℂ) * ∑ j, (↑(‖f j‖ ^ 2) : ℂ) := by
    push_cast
    rw [Finset.mul_sum, h]
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = (M : ℂ) * (f j * (starRingEnd ℂ) (f j)) := by ring
      _ = _ := by simp [Complex.mul_conj']
  exact_mod_cast h'

theorem convolution_energy (f g : ZMod M → ℂ) (B : ℝ)
    (hhat : ∀ k, ‖𝓕 g k‖ ≤ B) :
    (∑ x, ‖cyclicConv f g x‖ ^ 2) ≤ B ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  apply (mul_le_mul_iff_of_pos_left hM).mp
  rw [← finite_parseval (cyclicConv f g), mul_left_comm, ← finite_parseval f, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [dft_cyclicConv, norm_mul, mul_pow, mul_comm (B ^ 2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hhat k) 2) (sq_nonneg _)

end ReflectedLiouville

