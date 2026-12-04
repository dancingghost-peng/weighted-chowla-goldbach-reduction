import GoldbachChowla.Certificate.CellGeometryProjection
import GoldbachChowla.Weight.SignCapsFour

/-! The checker's actual dimension-dependent caps are valid at every actual
point enclosed by `cellBounds`. The uncapped raw-charge inequality is kept
as an explicit intermediate input, not asserted by this module. -/
set_option autoImplicit false
noncomputable section

namespace GoldbachChowla.Certificate

theorem enclosed_cellBounds_length (n : ℕ) (t : List ℕ) (U : List ℝ)
    (hcell : CellEncloses n (cellBounds n t) U) : U.length = t.length + 1 := by
  simpa only [cellBounds, List.length_append, List.length_singleton] using
    hcell.lows_length.symm

theorem cellBounds_lastLow_test_implies_high_coordinate (n : ℕ) (hn : 0 < n)
    (t : List ℕ) (U : List ℝ) (hcell : CellEncloses n (cellBounds n t) U)
    (hU : WeightH U) (htest : 9*n ≤ 16*(cellBounds n t).lastLow) :
    ∃ z ∈ U, (9 / 16 : ℝ) < z := by
  have hlen := enclosed_cellBounds_length n t U hcell
  have hi : t.length < U.length := by omega
  have hm : U.getD t.length 0 ∈ U := by
    rw [List.getD_eq_getElem U 0 hi]
    exact List.getElem_mem hi
  have hlo := hcell.lower t.length hi
  rw [cellBounds_lows_getD_last] at hlo
  have htestR : (9 : ℝ)*n ≤ 16*((cellBounds n t).lastLow : ℝ) := by
    exact_mod_cast htest
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hge : (9 / 16 : ℝ) ≤ U.getD t.length 0 := by
    apply (mul_le_mul_iff_right₀ hnR).mp
    nlinarith
  have hs : [U.getD t.length 0].Subperm U := (List.singleton_sublist.mpr hm).subperm
  rcases low_or_high_of_coagulation hU.1 hs with hl | hh
  · have hl' : U.getD t.length 0 < weightTheta := by simpa [WeightLow] using hl
    unfold weightTheta at hl'
    linarith
  · exact ⟨_, hm, by simpa [WeightHigh] using hh⟩

theorem cellBounds_lastHigh_test_implies_last_low (n : ℕ) (hn : 0 < n)
    (t : List ℕ) (U : List ℝ) (hcell : CellEncloses n (cellBounds n t) U)
    (hU : WeightH U) (htest : 16*(cellBounds n t).lastHigh ≤ 9*n) :
    U.getD t.length 0 < weightTheta := by
  have hlen := enclosed_cellBounds_length n t U hcell
  have hi : t.length < U.length := by omega
  have hm : U.getD t.length 0 ∈ U := by
    rw [List.getD_eq_getElem U 0 hi]
    exact List.getElem_mem hi
  have hhi := hcell.upper t.length hi
  rw [cellBounds_highs_getD_last] at hhi
  have htestR : (16 : ℝ)*((cellBounds n t).lastHigh : ℝ) ≤ 9*n := by
    exact_mod_cast htest
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : U.getD t.length 0 ≤ (9 / 16 : ℝ) := by
    apply (mul_le_mul_iff_right₀ hnR).mp
    nlinarith
  have hs : [U.getD t.length 0].Subperm U := (List.singleton_sublist.mpr hm).subperm
  rcases low_or_high_of_coagulation hU.1 hs with hl | hh
  · simpa [WeightLow] using hl
  · have hh' : (9 / 16 : ℝ) < U.getD t.length 0 := by simpa [WeightHigh] using hh
    linarith

theorem cellBounds_lastHigh_test_implies_all_low (n : ℕ) (hn : 0 < n)
    (t : List ℕ) (U : List ℝ) (hcell : CellEncloses n (cellBounds n t) U)
    (hU : WeightH U) (horder : U.Pairwise (· ≤ ·))
    (htest : 16*(cellBounds n t).lastHigh ≤ 9*n) : ∀ u ∈ U, u < weightTheta := by
  have hlen := enclosed_cellBounds_length n t U hcell
  have hiLast : t.length < U.length := by omega
  have hlast := cellBounds_lastHigh_test_implies_last_low n hn t U hcell hU htest
  rw [List.getD_eq_getElem U 0 hiLast] at hlast
  intro u hu
  rcases List.mem_iff_getElem.mp hu with ⟨i, hi, rfl⟩
  by_cases heq : i = t.length
  · subst i
    exact hlast
  · have hlt : i < t.length := by omega
    exact lt_of_le_of_lt ((List.pairwise_iff_getElem.mp horder) i t.length hi hiLast hlt) hlast

theorem scaled_loss_le_ten_of_length_three (U : List ℝ)
    (hU : WeightH U) (hlen : U.length = 3) : -5*indexSubsetSum U ≤ 10 := by
  rcases List.length_eq_three.mp hlen with ⟨a, b, c, rfl⟩
  linarith [indexSubsetSum_three_loss_le_two hU]

theorem scaled_loss_le_three_of_high_coordinate (U : List ℝ)
    (hU : WeightH U) (hlen : U.length = 3)
    (hhigh : ∃ z ∈ U, (9 / 16 : ℝ) < z) : -5*indexSubsetSum U ≤ 3 := by
  rcases List.length_eq_three.mp hlen with ⟨a, b, c, rfl⟩
  linarith [indexSubsetSum_three_loss_le_three_fifths_of_high_coordinate hU hhigh]

theorem scaled_loss_le_twenty_of_length_four (U : List ℝ)
    (hU : WeightH U) (hlen : U.length = 4) : -5*indexSubsetSum U ≤ 20 := by
  rcases List.length_eq_four.mp hlen with ⟨a, b, c, d, rfl⟩
  linarith [indexSubsetSum_four_loss_le_four hU]

theorem scaled_loss_le_nine_of_all_low (U : List ℝ)
    (hU : WeightH U) (hlen : U.length = 4) (hlow : ∀ u ∈ U, u < weightTheta) :
    -5*indexSubsetSum U ≤ 9 := by
  rcases List.length_eq_four.mp hlen with ⟨a, b, c, d, rfl⟩
  linarith [indexSubsetSum_four_loss_le_nine_fifths_of_all_low hU hlow]

/-- Passing from the actual raw charge to the actual capped charge preserves
the pointwise loss bound. The raw bound is the only charging input here. -/
theorem cappedCharge_bound_of_raw (n : ℕ) (hn : 0 < n) (t : List ℕ) (U : List ℝ)
    (hcell : CellEncloses n (cellBounds n t) U) (hU : WeightH U)
    (horder : U.Pairwise (· ≤ ·))
    (hraw : -5*indexSubsetSum U ≤ ((rawCharge n (cellBounds n t)).toNat : ℝ)) :
    -5*indexSubsetSum U ≤ (cappedCharge n (cellBounds n t) : ℝ) := by
  classical
  by_cases h3 : (cellBounds n t).lows.length = 3
  · have hlen : U.length = 3 := hcell.lows_length.symm.trans h3
    by_cases ht : 9*n ≤ 16*(cellBounds n t).lastLow
    · have hh := cellBounds_lastLow_test_implies_high_coordinate n hn t U hcell hU ht
      have hcap := scaled_loss_le_three_of_high_coordinate U hU hlen hh
      simpa only [cappedCharge, if_pos h3, if_pos ht, Nat.cast_min, Nat.cast_ofNat]
        using le_min hraw hcap
    · have hcap := scaled_loss_le_ten_of_length_three U hU hlen
      simpa only [cappedCharge, if_pos h3, if_neg ht, Nat.cast_min, Nat.cast_ofNat]
        using le_min hraw hcap
  · by_cases h4 : (cellBounds n t).lows.length = 4
    · have hlen : U.length = 4 := hcell.lows_length.symm.trans h4
      by_cases ht : 16*(cellBounds n t).lastHigh ≤ 9*n
      · have hh := cellBounds_lastHigh_test_implies_all_low n hn t U hcell hU horder ht
        have hcap := scaled_loss_le_nine_of_all_low U hU hlen hh
        simpa only [cappedCharge, if_neg h3, if_pos h4, if_pos ht, Nat.cast_min, Nat.cast_ofNat]
          using le_min hraw hcap
      · have hcap := scaled_loss_le_twenty_of_length_four U hU hlen
        simpa only [cappedCharge, if_neg h3, if_pos h4, if_neg ht, Nat.cast_min, Nat.cast_ofNat]
          using le_min hraw hcap
    · simpa only [cappedCharge, if_neg h3, if_neg h4] using hraw

theorem cappedCharge_bound_on_actual_projection (n : ℕ) (hn : 0 < n)
    (t : List ℕ) (r : ℕ) (x : Fin r → ℝ)
    (hcell : CellEncloses n (cellBounds n t) (projectionVector r x))
    (hx : actualDensityDomain r x)
    (hraw : -5*indexSubsetSum (projectionVector r x) ≤
      ((rawCharge n (cellBounds n t)).toNat : ℝ)) :
    -5*indexSubsetSum (projectionVector r x) ≤ (cappedCharge n (cellBounds n t) : ℝ) :=
  cappedCharge_bound_of_raw n hn t _ hcell hx.1 hx.2 hraw

end GoldbachChowla.Certificate
