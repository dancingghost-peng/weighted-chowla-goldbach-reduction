import GoldbachChowla.Analytic.SourcePrimeRectangleTuples
import Mathlib.Data.Nat.GCD.BigOperators

/-! Exact target-unit projection of the complete prime-tuple rectangle.
Free-coordinate and last-coordinate masks combine to the unit condition
on their product.  Repeated product representations retain multiplicity. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

theorem sourcePrimeRectangle_unit_term {k : ℕ} (N n : ℕ)
    (x : Fin k → ℕ) (p : ℕ) :
    (if ∀ i, (x i).Coprime N then
      (if p.Prime ∧ p.Coprime N ∧ (∏ i, x i)*p = n then (1 : ℝ) else 0) else 0) =
      if n.Coprime N then
        (if p.Prime ∧ (∏ i, x i)*p = n then (1 : ℝ) else 0) else 0 := by
  by_cases hn : (∏ i, x i)*p = n
  · have hunit : n.Coprime N ↔ (∀ i, (x i).Coprime N) ∧ p.Coprime N := by
      rw [← hn, Nat.coprime_mul_iff_left, Nat.coprime_fintype_prod_left_iff]
    by_cases hu : n.Coprime N
    · obtain ⟨hx, hp⟩ := hunit.mp hu
      rw [ite_eq_left hx, ite_eq_left hu]
      by_cases hprime : p.Prime
      · rw [ite_eq_left ⟨hprime, hp, hn⟩, ite_eq_left ⟨hprime, hn⟩]
      · rw [ite_eq_right (fun h => hprime h.1), ite_eq_right (fun h => hprime h.1)]
    · rw [ite_eq_right hu]
      by_cases hx : ∀ i, (x i).Coprime N
      · rw [ite_eq_left hx]
        exact ite_eq_right (fun h => hu (hunit.mpr ⟨hx, h.2.1⟩))
      · exact ite_eq_right hx
  · simp only [hn, and_false, ite_false, ite_self]

theorem sourcePrimeRectangleSource_eq_unit_tuple_sum {k : ℕ}
    (I : Fin k → Finset ℕ) (N Na U n : ℕ) (J : Finset ℕ)
    (hJ : J ⊆ Finset.Icc 1 U)
    (hprodall : ∀ x ∈ sourcePrimeRectangleFreeTuples I (fun _ => True), (∏ i, x i) ≤ Na) :
    sourcePrimeRectangleSource I (fun x => ∀ i, (x i).Coprime N) J Na U N n =
      if n.Coprime N then
        ∑ x ∈ sourcePrimeRectangleFreeTuples I (fun _ => True), ∑ p ∈ J,
          if p.Prime ∧ (∏ i, x i)*p = n then (1 : ℝ) else 0
      else 0 := by
  have hcarrier : sourcePrimeRectangleFreeTuples I (fun x => ∀ i, (x i).Coprime N) =
      (sourcePrimeRectangleFreeTuples I (fun _ => True)).filter
        (fun x => ∀ i, (x i).Coprime N) := by
    ext x
    simp only [sourcePrimeRectangleFreeTuples, Finset.mem_filter]
    tauto
  have hprodmask : ∀ x ∈ sourcePrimeRectangleFreeTuples I
      (fun x => ∀ i, (x i).Coprime N), (∏ i, x i) ≤ Na := by
    intro x hx
    rw [hcarrier] at hx
    exact hprodall x (Finset.mem_filter.mp hx).1
  rw [sourcePrimeRectangleSource_eq_tuple_sum I (fun x => ∀ i, (x i).Coprime N)
    N Na U n J hJ hprodmask, hcarrier, Finset.sum_filter]
  have hmove (P : Prop) [Decidable P] (S : Finset ℕ) (f : ℕ → ℝ) :
      (if P then ∑ p ∈ S, f p else 0) = ∑ p ∈ S, if P then f p else 0 := by
    by_cases hP : P <;> simp [hP]
  have hmoveOuter (P : Prop) [Decidable P] (S : Finset (Fin k → ℕ)) (f : (Fin k → ℕ) → ℝ) :
      (if P then ∑ x ∈ S, f x else 0) = ∑ x ∈ S, if P then f x else 0 := by
    by_cases hP : P <;> simp [hP]
  simp_rw [hmoveOuter, hmove]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro p hp
  exact sourcePrimeRectangle_unit_term N n x p

end GoldbachChowla
