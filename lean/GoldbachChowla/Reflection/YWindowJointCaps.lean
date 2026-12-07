import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Finite dual inequality for the row, column and cell bounds in the
three-prime source box. The normalized arithmetic masses are inputs. -/
set_option autoImplicit false
open scoped BigOperators

namespace GoldbachChowla.YWindow

theorem joint_caps_upper {r c : ℕ}
    (mass weight cap : Fin r → Fin c → ℝ)
    (rows lam : Fin r → ℝ) (cols mu : Fin c → ℝ)
    (hm : ∀ i j, 0 ≤ mass i j) (hcap : ∀ i j, mass i j ≤ cap i j)
    (hrow : ∀ i, (∑ j, mass i j) ≤ rows i)
    (hcol : ∀ j, (∑ i, mass i j) ≤ cols j)
    (hl : ∀ i, 0 ≤ lam i) (hu : ∀ j, 0 ≤ mu j) :
    (∑ i, ∑ j, weight i j * mass i j) ≤
      (∑ i, lam i * rows i) + (∑ j, mu j * cols j) +
        ∑ i, ∑ j, max 0 (weight i j - lam i - mu j) * cap i j := by
  let tail := fun i j => max 0 (weight i j - lam i - mu j)
  have hpoint (i : Fin r) (j : Fin c) :
      weight i j * mass i j ≤ lam i * mass i j + mu j * mass i j +
        tail i j * cap i j := by
    have hw : weight i j ≤ lam i + mu j + tail i j := by
      have hh := le_max_right (0 : ℝ) (weight i j - lam i - mu j)
      dsimp [tail]
      linarith only [hh]
    have h₁ := mul_le_mul_of_nonneg_right hw (hm i j)
    have h₂ := mul_le_mul_of_nonneg_left (hcap i j)
      (le_max_left (0 : ℝ) (weight i j - lam i - mu j))
    change tail i j * mass i j ≤ tail i j * cap i j at h₂
    linarith only [h₁, h₂]
  have hrows : (∑ i : Fin r, ∑ j : Fin c, lam i * mass i j) ≤ ∑ i, lam i * rows i := by
    simp only [← Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hl i)
  have hcols : (∑ i : Fin r, ∑ j : Fin c, mu j * mass i j) ≤ ∑ j, mu j * cols j := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcol j) (hu j)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin r))) =>
    Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin c))) => hpoint i j))
  simp only [Finset.sum_add_distrib] at hsum
  change _ ≤ _ + _ + ∑ i, ∑ j, tail i j * cap i j
  linarith only [hsum, hrows, hcols]

/-- Integer outward rounding, with no floating-point trusted step. -/
def roundUp (n d : ℕ) : ℕ := (n + d - 1) / d

theorem le_roundUp_mul (n d : ℕ) (hd : 0 < d) : n ≤ roundUp n d * d := by
  unfold roundUp
  have h := Nat.mod_add_div (n + d - 1) d
  have hr := Nat.mod_lt (n + d - 1) hd
  rw [Nat.mul_comm d] at h
  omega

theorem ratio_le_roundUp (n d : ℕ) (hd : 0 < d) :
    (n : ℝ) / (d : ℝ) ≤ (roundUp n d : ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hd : 0 < (d : ℝ))).2
  exact_mod_cast le_roundUp_mul n d hd

end GoldbachChowla.YWindow
