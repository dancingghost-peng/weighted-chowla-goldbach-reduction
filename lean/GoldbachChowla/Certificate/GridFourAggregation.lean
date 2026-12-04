import GoldbachChowla.Certificate.GridFourBase
import Mathlib.Data.List.Forall2

/-! Aggregate verified leaves with variables still abstract. Closed
enumeration trees are never unfolded by the numerical aggregation files. -/
set_option autoImplicit false

namespace GoldbachChowla.Certificate

theorem gridFour_forall₂_sum_le {u v : List ℕ}
    (h : List.Forall₂ (· ≤ ·) u v) : u.sum ≤ v.sum := by
  induction h with
  | nil => exact le_rfl
  | cons hab _ ih => exact Nat.add_le_add hab ih

theorem gridFour_forall₂_map_append {f : ℕ → ℕ} {L₁ L₂ V₁ V₂ : List ℕ}
    (h₁ : List.Forall₂ (· ≤ ·) (L₁.map f) V₁)
    (h₂ : List.Forall₂ (· ≤ ·) (L₂.map f) V₂) :
    List.Forall₂ (· ≤ ·) ((L₁ ++ L₂).map f) (V₁ ++ V₂) := by
  rw [List.map_append]
  exact List.rel_append h₁ h₂

theorem gridFourNode_le (n r : ℕ) (t L values : List ℕ) (ht : t.sum < n)
    (hrange : gridBranchRange n r t = L)
    (hlist : List.Forall₂ (· ≤ ·)
      (L.map (fun j => gridKernelSum n r (t ++ [j]))) values) :
    gridKernelSum n (r + 1) t ≤ values.sum := by
  rw [gridKernelSum_step n r t ht, hrange]
  exact gridFour_forall₂_sum_le hlist

end GoldbachChowla.Certificate
