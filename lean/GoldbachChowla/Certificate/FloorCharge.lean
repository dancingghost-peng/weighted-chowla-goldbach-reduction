import GoldbachChowla.Certificate.CellCapsCharge
import GoldbachChowla.Certificate.EnumerationCoverage

/-! The actual floor cell receives the correct charge. All active-cell
guards and the positive denominator are derived; small coordinates are
handled by the proved exact cancellation. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.Certificate

theorem cellBounds_active_of_budget (n : ℕ) (t : List ℕ) (ht : 0 < t.length)
    (hb : t.sum + t.getLastD 0 < n) :
    (cellBounds n t).lastLow < (cellBounds n t).lastHigh := by
  change max (t.getLastD 0) (n-t.sum-t.length) < n-t.sum
  apply max_lt
  · omega
  · omega

theorem cellBounds_lows_prod_pos_of_lower (n c : ℕ) (t : List ℕ)
    (ht : 0 < t.length) (hc : 0 < c) (hl : ∀ a ∈ t, c ≤ a) :
    0 < (cellBounds n t).lows.prod := by
  have htne : t ≠ [] := by intro heq; simp [heq] at ht
  have hlastmem : t.getLastD 0 ∈ t := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast htne]
    exact List.getLast_mem htne
  have hlast : c ≤ (cellBounds n t).lastLow :=
    (hl _ hlastmem).trans (le_max_left _ _)
  apply Nat.pos_of_ne_zero
  apply List.prod_ne_zero
  intro hz
  change 0 ∈ t ++ [(cellBounds n t).lastLow] at hz
  rcases List.mem_append.mp hz with hzero | hzero
  · exact (not_le_of_gt hc) (hl 0 hzero)
  · have hz' : (cellBounds n t).lastLow = 0 := (List.mem_singleton.mp hzero).symm
    omega

theorem floorPrefix_large_coordinate_lower (n : ℕ) (X : List ℝ)
    (hX : ∀ x ∈ X, (1/8 : ℝ) < x) :
    ∀ a ∈ floorPrefix n X, n/8 ≤ a := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  have h8 : ((n/8 : ℕ) : ℝ) ≤ (n : ℝ)*(1/8) := by
    have h := Nat.div_mul_le_self n 8
    have hR : ((n/8 : ℕ) : ℝ)*8 ≤ n := by exact_mod_cast h
    linarith
  have hnx : (n : ℝ)*(1/8) ≤ (n : ℝ)*x :=
    mul_le_mul_of_nonneg_left (hX x hx).le (Nat.cast_nonneg n)
  exact (Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg n)
    (by linarith [hX x hx] : 0 ≤ x))).mpr (h8.trans hnx)

theorem actualLossIntegrand_le_floorCharge (n : ℕ) (hn : 8 ≤ n)
    (r : ℕ) (x : Fin r → ℝ) (hx : actualDensityDomain r x)
    (hb : (floorPrefix n (List.ofFn x)).sum +
      (floorPrefix n (List.ofFn x)).getLastD 0 < n) :
    actualLossIntegrand r x ≤
      (cellCharge n (floorPrefix n (List.ofFn x)) : ℝ) / scale * (n : ℝ)^r := by
  by_cases hsmall : ∃ z ∈ projectionVector r x, z ≤ (1/8 : ℝ)
  · rw [actualLossIntegrand_eq_zero_of_small_coordinate r x hsmall]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (pow_nonneg (Nat.cast_nonneg n) r)
  push_neg at hsmall
  have hnpos : 0 < n := by omega
  have hrl : 2 ≤ r+1 := by simpa only [projectionVector_length] using hx.1.2.2
  have ht : 0 < (floorPrefix n (List.ofFn x)).length := by
    simp only [floorPrefix_length, List.length_ofFn]
    omega
  have hlarge : ∀ z ∈ List.ofFn x, (1/8 : ℝ) < z := by
    intro z hz
    exact hsmall z (List.mem_append.mpr (Or.inl hz))
  have hrough := floorPrefix_large_coordinate_lower n (List.ofFn x) hlarge
  have hprod := cellBounds_lows_prod_pos_of_lower n (n/8)
    (floorPrefix n (List.ofFn x)) ht (by omega) hrough
  exact actualLossIntegrand_le_active_cellCharge n hnpos _ r x hx
    (floorPrefix_encloses_actual_projection n r x hx) hprod
    (floorPrefix_ordered_on_domain n r x hx)
    (cellBounds_active_of_budget n _ ht hb)
    (floorPrefix_not_rejected_on_domain n hnpos r x hx)

end GoldbachChowla.Certificate
