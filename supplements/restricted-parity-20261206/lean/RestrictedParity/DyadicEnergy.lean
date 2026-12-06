import RestrictedParity.Incidence
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Finite one-sided energy criterion for the three-prime trial window.
At a fixed target, `g j` is the triangular average of the error at
dyadic width `2^j`. Its coarse value and energy are analytic inputs. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla.RestrictedParity

def layerWeight (j : ℕ) : ℝ := ((j : ℝ) + 1) * (j + 2)

theorem layerWeight_pos (j : ℕ) : 0 < layerWeight j := by
  unfold layerWeight
  positivity

theorem reciprocal_weight_sum (n : ℕ) :
    ∑ j ∈ Finset.range n, (layerWeight j)⁻¹ = 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold layerWeight
    push_cast
    have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
    have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
    have h₃ : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

def loss (g : ℕ → ℝ) (j : ℕ) : ℝ := max 0 (g (j + 1) - g j)

theorem total_loss_sq_le_energy (g : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, loss g j) ^ 2 ≤
      ∑ j ∈ Finset.range n, layerWeight j * loss g j ^ 2 := by
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range n)
    (r := loss g) (f := fun j => (layerWeight j)⁻¹)
    (g := fun j => layerWeight j * loss g j ^ 2)
    (fun j _ => inv_nonneg.mpr (layerWeight_pos j).le)
    (fun j _ => mul_nonneg (layerWeight_pos j).le (sq_nonneg _))
    (fun j _ => by rw [← mul_assoc, inv_mul_cancel₀ (layerWeight_pos j).ne', one_mul])
  have hw : ∑ j ∈ Finset.range n, (layerWeight j)⁻¹ ≤ 1 := by
    rw [reciprocal_weight_sum]
    linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]
  exact hcs.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hw
      (Finset.sum_nonneg (s := Finset.range n) (fun j _ =>
        mul_nonneg (layerWeight_pos j).le (sq_nonneg (loss g j)))))

theorem coarse_sub_center_le_loss (g : ℕ → ℝ) (n : ℕ) :
    g n - g 0 ≤ ∑ j ∈ Finset.range n, loss g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hj : g (n + 1) - g n ≤ loss g n := le_max_right _ _
    linarith

/-- Combine a coarse lower bound and an upper bound on the one-sided energy. -/
theorem lower_of_coarse_and_energy (g : ℕ → ℝ) (n : ℕ) (P M V a b : ℝ)
    (hV : 0 ≤ V) (hb : 0 ≤ b)
    (hcenter : g 0 = P - M) (hcoarse : -a * V ≤ g n)
    (henergy : (∑ j ∈ Finset.range n, layerWeight j * loss g j ^ 2)
      ≤ (b * V) ^ 2) :
    M - (a + b) * V ≤ P := by
  have hs := (total_loss_sq_le_energy g n).trans henergy
  have hsum : (∑ j ∈ Finset.range n, loss g j) ≤ b * V := by
    by_contra! h
    have hpos : 0 < (∑ j ∈ Finset.range n, loss g j) + b * V := by
      linarith only [h, mul_nonneg hb hV]
    nlinarith only [hs, mul_pos (sub_pos.mpr h) hpos]
  linarith only [hcenter, hcoarse, hsum, coarse_sub_center_le_loss g n]

/-- Original trial-window thresholds. -/
theorem trial_lower_of_energy (g : ℕ → ℝ) (n : ℕ) (P M V : ℝ) (hV : 0 ≤ V)
    (hcenter : g 0 = P - M) (hcoarse : -(1 / 100 : ℝ) * V ≤ g n)
    (henergy : (∑ j ∈ Finset.range n, layerWeight j * loss g j ^ 2)
      ≤ ((49 / 100 : ℝ) * V) ^ 2) :
    M - (1 / 2 : ℝ) * V ≤ P := by
  have h := lower_of_coarse_and_energy g n P M V (1/100) (49/100)
    hV (by norm_num) hcenter hcoarse henergy
  norm_num at h ⊢
  exact h

/-- The unit residues of a centre representation when `3 ∤ N`. -/
theorem center_mod_three (a b N : ℤ) (hN : N % 3 ≠ 0)
    (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) (ht : a + b = N) :
    a % 3 = (-N) % 3 ∧ b % 3 = (-N) % 3 := by
  omega

/-- On the two selected unit classes the shell width permits only five
possible shifts. The four nonzero shifts are ruled out modulo three. -/
theorem only_center_in_reduced_modulus (a b N s h : ℤ)
    (ha : a % 3 = (-N) % 3) (hb : b % 3 = (-N) % 3) (hs : s % 3 ≠ 0)
    (hlo : -3 < h) (hhi : h < 3) (heq : a + b - N = h * s) :
    a + b = N := by
  interval_cases h <;> simp_all <;> omega

/-- Moment lengths in the lower slice of the fifth prime coordinate.
The coordinates are the logarithmic shares in the partner product. -/
theorem holder_lengths_lower_slice (x₁ x₂ x₃ x₄ d : ℝ)
    (hsum : x₁ + x₂ + x₃ + x₄ + d = 1)
    (h₁ : x₁ ≤ 106 / 1000) (h₂ : x₂ ≤ 113 / 1000)
    (h₃ : x₃ ≤ 121 / 1000) (h₄ : x₄ ≤ 184 / 1000)
    (hd : d ≤ 4776 / 10000) :
    9552 / 10000 ≤ 4 * x₃ + d ∧
    9552 / 10000 ≤ x₂ + 2 * x₄ + d ∧
    9552 / 10000 ≤ 3 * x₂ + x₄ + d ∧
    9552 / 10000 ≤ 4 * x₁ + x₂ + d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Moment lengths in the upper slice of the fifth prime coordinate. -/
theorem holder_lengths_upper_slice (x₁ x₂ x₃ x₄ d : ℝ)
    (h₁ : 101 / 1000 ≤ x₁) (h₂ : 107 / 1000 ≤ x₂)
    (h₃ : 116 / 1000 ≤ x₃) (h₄ : 177 / 1000 ≤ x₄)
    (hd : 4776 / 10000 ≤ d) :
    9552 / 10000 ≤ 2 * d ∧
    9552 / 10000 ≤ x₁ + 2 * x₂ + 4 * x₃ + x₄ ∧
    9552 / 10000 ≤ x₁ + 8 * x₂ ∧
    9552 / 10000 ≤ 2 * x₁ + x₂ + x₃ + 3 * x₄ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end GoldbachChowla.RestrictedParity
