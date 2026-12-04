import GoldbachChowla.Certificate.CellGeometry
import Mathlib.Data.List.Forall2

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla.Certificate

/-- The closure of the actual projected mesh cube. The half-open cube used
for integration is a subset of this pointwise closed enclosure. -/
def ProjectionCube (n : ℕ) (t : List ℕ) (X : List ℝ) : Prop :=
  List.Forall₂ (fun (a : ℕ) (x : ℝ) => (a : ℝ) ≤ (n : ℝ)*x ∧ (n : ℝ)*x ≤ a+1) t X

theorem projectionCube_get (n : ℕ) (t : List ℕ) (X : List ℝ)
    (hcube : ProjectionCube n t X) (i : ℕ) (hi : i < t.length) :
    (t.getD i 0 : ℝ) ≤ (n : ℝ)*X.getD i 0 ∧
      (n : ℝ)*X.getD i 0 ≤ (t.getD i 0 : ℝ)+1 := by
  have hiX : i < X.length := by rwa [← hcube.length_eq]
  rw [List.getD_eq_getElem t 0 hi, List.getD_eq_getElem X 0 hiX]
  exact hcube.get hi hiX

theorem projectionCube_sum (n : ℕ) (t : List ℕ) (X : List ℝ)
    (hcube : ProjectionCube n t X) :
    (t.sum : ℝ) ≤ (n : ℝ)*X.sum ∧
      (n : ℝ)*X.sum ≤ (t.sum : ℝ)+t.length := by
  induction hcube with
  | nil => simp
  | @cons a x t X hax hrest ih =>
      simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      constructor <;> nlinarith [hax.1, hax.2, ih.1, ih.2]

theorem getLastD_eq_getD_pred_length (t : List ℕ) :
    t.getLastD 0 = t.getD (t.length-1) 0 := by
  simp only [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]

theorem cellBounds_lows_getD_lt (n : ℕ) (t : List ℕ) (i : ℕ) (hi : i < t.length) :
    (cellBounds n t).lows.getD i 0 = t.getD i 0 := by
  exact List.getD_append t _ 0 i hi

theorem cellBounds_highs_getD_lt (n : ℕ) (t : List ℕ) (i : ℕ) (hi : i < t.length) :
    (cellBounds n t).highs.getD i 0 = t.getD i 0 + 1 := by
  change ((t.map (·+1)) ++ [n-t.sum]).getD i 0 = t.getD i 0 + 1
  rw [List.getD_append _ _ _ _ (by simpa using hi),
    List.getD_eq_getElem _ 0 (by simpa using hi), List.getD_eq_getElem t 0 hi]
  simp

theorem cellBounds_lows_getD_last (n : ℕ) (t : List ℕ) :
    (cellBounds n t).lows.getD t.length 0 = (cellBounds n t).lastLow := by
  change (t ++ [max (t.getLastD 0) (n-t.sum-t.length)]).getD t.length 0 = _
  rw [List.getD_append_right _ _ _ _ (le_refl _)]
  simp [cellBounds]

theorem cellBounds_highs_getD_last (n : ℕ) (t : List ℕ) :
    (cellBounds n t).highs.getD t.length 0 = (cellBounds n t).lastHigh := by
  change ((t.map (·+1)) ++ [n-t.sum]).getD t.length 0 = _
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp [cellBounds]

/-- This constructs the enclosure from the actual `cellBounds` formula,
including both terms of its dependent-coordinate maximum and the saturating
natural-number subtractions. No enclosure is assumed as an interface. -/
theorem cellBounds_encloses_projected_cube (n : ℕ) (t : List ℕ) (X : List ℝ)
    (ht : 0 < t.length) (hcube : ProjectionCube n t X)
    (horder : (X ++ [1-X.sum]).Pairwise (· ≤ ·)) (hlast : 0 ≤ 1-X.sum) :
    CellEncloses n (cellBounds n t) (X ++ [1-X.sum]) := by
  have hlen := hcube.length_eq
  have hsum := projectionCube_sum n t X hcube
  have hnonneg := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hlast
  have hsumN : t.sum ≤ n := by
    exact_mod_cast (show (t.sum : ℝ) ≤ n by nlinarith [hsum.1])
  have hi : t.length-1 < t.length := by omega
  have hiX : t.length-1 < X.length := by rwa [← hlen]
  have hxmem : X.getD (t.length-1) 0 ∈ X := by
    rw [List.getD_eq_getElem X 0 hiX]
    exact List.getElem_mem hiX
  have hrel : X.getD (t.length-1) 0 ≤ 1-X.sum :=
    (List.pairwise_append.mp horder).2.2 _ hxmem _ (by simp)
  have hfirst : (t.getLastD 0 : ℝ) ≤ (n : ℝ)*(1-X.sum) := by
    have h := (projectionCube_get n t X hcube (t.length-1) hi).1
    rw [← getLastD_eq_getD_pred_length t] at h
    exact h.trans (mul_le_mul_of_nonneg_left hrel (Nat.cast_nonneg n))
  have hsecond : ((n-t.sum-t.length : ℕ) : ℝ) ≤ (n : ℝ)*(1-X.sum) := by
    by_cases hdiff : t.length ≤ n-t.sum
    · rw [Nat.cast_sub hdiff, Nat.cast_sub hsumN]
      nlinarith [hsum.2]
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hdiff)), Nat.cast_zero]
      exact hnonneg
  have hloLast : ((cellBounds n t).lastLow : ℝ) ≤ (n : ℝ)*(1-X.sum) := by
    change ((max (t.getLastD 0) (n-t.sum-t.length) : ℕ) : ℝ) ≤ _
    rw [Nat.cast_max]
    exact max_le hfirst hsecond
  have hhiLast : (n : ℝ)*(1-X.sum) ≤ ((cellBounds n t).lastHigh : ℝ) := by
    change _ ≤ ((n-t.sum : ℕ) : ℝ)
    rw [Nat.cast_sub hsumN]
    nlinarith [hsum.1]
  have hfullLast : (X ++ [1-X.sum]).getD t.length 0 = 1-X.sum := by
    rw [hlen, List.getD_append_right _ _ _ _ (le_refl _)]
    simp
  refine ⟨by simp [cellBounds, hlen], by simp [cellBounds, hlen], ?_, ?_⟩
  · intro i hiFull
    by_cases hit : i < t.length
    · have hiX' : i < X.length := by rwa [← hlen]
      rw [cellBounds_lows_getD_lt n t i hit,
        List.getD_append X _ 0 i hiX']
      exact (projectionCube_get n t X hcube i hit).1
    · have hieq : i = t.length := by
        simp only [List.length_append, List.length_singleton] at hiFull
        omega
      subst i
      rw [cellBounds_lows_getD_last, hfullLast]
      exact hloLast
  · intro i hiFull
    by_cases hit : i < t.length
    · have hiX' : i < X.length := by rwa [← hlen]
      rw [cellBounds_highs_getD_lt n t i hit,
        List.getD_append X _ 0 i hiX', Nat.cast_add, Nat.cast_one]
      exact (projectionCube_get n t X hcube i hit).2
    · have hieq : i = t.length := by
        simp only [List.length_append, List.length_singleton] at hiFull
        omega
      subst i
      rw [cellBounds_highs_getD_last, hfullLast]
      exact hhiLast

theorem cellBounds_encloses_actual_projection (n : ℕ) (t : List ℕ)
    (r : ℕ) (x : Fin r → ℝ) (ht : 0 < t.length)
    (hcube : ProjectionCube n t (List.ofFn x)) (hx : actualDensityDomain r x) :
    CellEncloses n (cellBounds n t) (projectionVector r x) := by
  have hlastmem : 1-(∑ i, x i) ∈ projectionVector r x := by simp [projectionVector]
  have hlastpos := projectionVector_positive_on_domain r x hx _ hlastmem
  have hlast : 0 ≤ 1-(List.ofFn x).sum := by
    simpa only [List.sum_ofFn] using le_of_lt hlastpos
  have horder : ((List.ofFn x) ++ [1-(List.ofFn x).sum]).Pairwise (· ≤ ·) := by
    simpa only [projectionVector, List.sum_ofFn] using hx.2
  simpa only [projectionVector, List.sum_ofFn] using
    cellBounds_encloses_projected_cube n t (List.ofFn x) ht hcube horder hlast

end GoldbachChowla.Certificate
