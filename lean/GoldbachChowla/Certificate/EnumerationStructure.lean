import GoldbachChowla.Certificate.IntegerChecker
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range
import Mathlib.Data.List.GetD

/-! Structural invariants of the actual parent enumerator. Distinct branches
are distinguished by the newly appended coordinate. -/

set_option autoImplicit false

namespace GoldbachChowla.Certificate

theorem enumerateAux_length (n r : ℕ) (p t : List ℕ)
    (ht : t ∈ enumerateAux n r p) : t.length = p.length + r := by
  induction r generalizing p with
  | zero =>
    simp only [enumerateAux, List.mem_singleton] at ht
    subst t
    omega
  | succ r ih =>
    by_cases hp : p.sum < n
    · rw [enumerateAux, if_pos hp] at ht
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp ht
      have hlen := ih (p ++ [j]) hj
      simp only [List.length_append, List.length_singleton] at hlen
      omega
    · simp only [enumerateAux, if_neg hp, List.not_mem_nil] at ht

theorem enumerateParents_length (k n : ℕ) (t : List ℕ)
    (ht : t ∈ enumerateParents k n) : t.length = k - 1 := by
  simpa only [List.length_nil, Nat.zero_add] using
    enumerateAux_length n (k - 1) [] t ht

theorem enumerateAux_extends (n r : ℕ) (p t : List ℕ)
    (ht : t ∈ enumerateAux n r p) : ∃ s, t = p ++ s := by
  induction r generalizing p with
  | zero =>
    simp only [enumerateAux, List.mem_singleton] at ht
    subst t
    exact ⟨[], by simp⟩
  | succ r ih =>
    by_cases hp : p.sum < n
    · rw [enumerateAux, if_pos hp] at ht
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp ht
      obtain ⟨s, rfl⟩ := ih (p ++ [j]) hj
      exact ⟨j :: s, by simp only [List.append_assoc, List.singleton_append]⟩
    · simp only [enumerateAux, if_neg hp, List.not_mem_nil] at ht

theorem enumerateAux_branch_getD (n r : ℕ) (p t : List ℕ) (j : ℕ)
    (ht : t ∈ enumerateAux n r (p ++ [j])) : t.getD p.length 0 = j := by
  obtain ⟨s, rfl⟩ := enumerateAux_extends n r (p ++ [j]) t ht
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (le_refl _)]
  simp

theorem enumerateAux_nodup (n r : ℕ) (p : List ℕ) :
    (enumerateAux n r p).Nodup := by
  induction r generalizing p with
  | zero => simp [enumerateAux]
  | succ r ih =>
    by_cases hp : p.sum < n
    · rw [enumerateAux, if_pos hp]
      apply List.nodup_flatMap.mpr
      refine ⟨fun j _ => ih (p ++ [j]), ?_⟩
      apply (List.nodup_range' (s := p.getLastD (n / 8))
        (n := (n - p.sum - 1) / (r + 2) + 1 - p.getLastD (n / 8))).imp
      intro j l hjl t htj htl
      have hj := enumerateAux_branch_getD n r p t j htj
      have hl := enumerateAux_branch_getD n r p t l htl
      exact hjl (hj.symm.trans hl)
    · simp [enumerateAux, hp]

theorem enumerateParents_nodup (k n : ℕ) : (enumerateParents k n).Nodup :=
  enumerateAux_nodup n (k - 1) []

end GoldbachChowla.Certificate
