import GoldbachChowla.Certificate.IntegerChecker
import GoldbachChowla.Weight.Geometry
import GoldbachChowla.Weight.Density
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD

/-! Pointwise geometric soundness for the actual integer checker. Bounds are
kept in mesh units; this avoids rounding the normalized real coordinates.
No numerical row or integral estimate is assumed in this file. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla.Certificate

/-- An actual checker bound encloses a real coordinate list in mesh units. -/
structure CellEncloses (n : ℕ) (b : CellBounds) (U : List ℝ) : Prop where
  lows_length : b.lows.length = U.length
  highs_length : b.highs.length = U.length
  lower : ∀ i < U.length, (b.lows.getD i 0 : ℝ) ≤ (n : ℝ) * U.getD i 0
  upper : ∀ i < U.length, (n : ℝ) * U.getD i 0 ≤ (b.highs.getD i 0 : ℝ)

def coordinateSubsum (U : List ℝ) (s : Finset ℕ) : ℝ := ∑ i ∈ s, U.getD i 0

/-- Indices, rather than coordinate values, are filtered. Repeated values
therefore remain separate coordinates. -/
def selectedFinIndices (U : List ℝ) (s : Finset ℕ) : List (Fin U.length) :=
  (List.finRange U.length).filter (fun i => decide ((i : ℕ) ∈ s))

def indexSelection (U : List ℝ) (s : Finset ℕ) : List ℝ :=
  (selectedFinIndices U s).map U.get

theorem mem_selectedFinIndices (U : List ℝ) (s : Finset ℕ) (i : Fin U.length) :
    i ∈ selectedFinIndices U s ↔ (i : ℕ) ∈ s := by
  simp [selectedFinIndices]

theorem selectedFinIndices_nodup (U : List ℝ) (s : Finset ℕ) :
    (selectedFinIndices U s).Nodup :=
  (List.nodup_finRange U.length).filter _

theorem indexSelection_sublist (U : List ℝ) (s : Finset ℕ) :
    (indexSelection U s).Sublist U := by
  have h : (selectedFinIndices U s).Sublist (List.finRange U.length) := List.filter_sublist
  simpa only [indexSelection, ← List.ofFn_eq_map, List.ofFn_get] using h.map U.get

theorem indexSelection_sum (U : List ℝ) (s : Finset ℕ)
    (hs : s ⊆ Finset.range U.length) :
    (indexSelection U s).sum = coordinateSubsum U s := by
  classical
  unfold indexSelection coordinateSubsum
  rw [← List.sum_toFinset U.get (selectedFinIndices_nodup U s)]
  apply Finset.sum_bij (fun (i : Fin U.length) _ => (i : ℕ))
  · intro i hi
    exact (mem_selectedFinIndices U s i).mp (List.mem_toFinset.mp hi)
  · intro i _ j _ hij
    exact Fin.ext hij
  · intro i hi
    have hil : i < U.length := Finset.mem_range.mp (hs hi)
    exact ⟨⟨i, hil⟩, List.mem_toFinset.mpr
      ((mem_selectedFinIndices U s ⟨i, hil⟩).mpr hi), rfl⟩
  · intro i _
    rw [List.getD_eq_getElem U 0 i.isLt]
    rfl

theorem subsetBound_lower (n : ℕ) (b : CellBounds) (U : List ℝ)
    (hcell : CellEncloses n b U) (s : Finset ℕ)
    (hs : s ⊆ Finset.range U.length) :
    (subsetBound b.lows s : ℝ) ≤ (n : ℝ) * coordinateSubsum U s := by
  calc
    _ = ∑ i ∈ s, (b.lows.getD i 0 : ℝ) := by simp [subsetBound]
    _ ≤ ∑ i ∈ s, (n : ℝ) * U.getD i 0 := by
      apply Finset.sum_le_sum
      intro i hi
      exact hcell.lower i (Finset.mem_range.mp (hs hi))
    _ = _ := by rw [coordinateSubsum, Finset.mul_sum]

theorem subsetBound_upper (n : ℕ) (b : CellBounds) (U : List ℝ)
    (hcell : CellEncloses n b U) (s : Finset ℕ)
    (hs : s ⊆ Finset.range U.length) :
    (n : ℝ) * coordinateSubsum U s ≤ (subsetBound b.highs s : ℝ) := by
  calc
    _ = ∑ i ∈ s, (n : ℝ) * U.getD i 0 := by rw [coordinateSubsum, Finset.mul_sum]
    _ ≤ ∑ i ∈ s, (b.highs.getD i 0 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      exact hcell.upper i (Finset.mem_range.mp (hs hi))
    _ = _ := by simp [subsetBound]

theorem properSubsets_subset_range (k : ℕ) {s : Finset ℕ} (hs : s ∈ properSubsets k) :
    s ⊆ Finset.range k :=
  Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1

/-- The checker's actual `rejected` rule excludes every real point of the
actual rough coagulation domain enclosed by these integer bounds. -/
theorem rejected_excludes_weightH (n : ℕ) (hn : 0 < n) (b : CellBounds) (U : List ℝ)
    (hcell : CellEncloses n b U) (hrej : rejected n b = true) : ¬ WeightH U := by
  have hbad : ((properSubsets b.lows.length).filter (fun s =>
      7*n ≤ 16*subsetBound b.lows s ∧ 16*subsetBound b.highs s ≤ 9*n)).Nonempty := by
    simpa only [rejected, decide_eq_true_eq] using hrej
  obtain ⟨s, hs⟩ := hbad
  obtain ⟨hsproper, hslo, hshi⟩ := Finset.mem_filter.mp hs
  have hsrange : s ⊆ Finset.range U.length := by
    have h := properSubsets_subset_range b.lows.length hsproper
    rwa [hcell.lows_length] at h
  have hlo := subsetBound_lower n b U hcell s hsrange
  have hhi := subsetBound_upper n b U hcell s hsrange
  have h7 : (7 : ℝ)*n ≤ 16*(subsetBound b.lows s : ℝ) := by exact_mod_cast hslo
  have h9 : (16 : ℝ)*(subsetBound b.highs s : ℝ) ≤ 9*n := by exact_mod_cast hshi
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hbandlo : (7/16 : ℝ) ≤ coordinateSubsum U s := by
    apply (mul_le_mul_iff_right₀ hnR).mp
    nlinarith
  have hbandhi : coordinateSubsum U s ≤ (9/16 : ℝ) := by
    apply (mul_le_mul_iff_right₀ hnR).mp
    nlinarith
  intro hU
  have hb := low_or_high_of_coagulation hU.1 (indexSelection_sublist U s).subperm
  have hsum := indexSelection_sum U s hsrange
  rcases hb with hl | hh
  · unfold WeightLow weightTheta at hl
    rw [hsum] at hl
    linarith
  · unfold WeightHigh at hh
    rw [hsum] at hh
    linarith

theorem rejected_excludes_actualDensityDomain (n : ℕ) (hn : 0 < n) (t : List ℕ)
    (r : ℕ) (x : Fin r → ℝ)
    (hcell : CellEncloses n (cellBounds n t) (projectionVector r x))
    (hrej : rejected n (cellBounds n t) = true) : ¬ actualDensityDomain r x := by
  intro hx
  exact rejected_excludes_weightH n hn (cellBounds n t) (projectionVector r x) hcell hrej hx.1

theorem actualLossIntegrand_eq_zero_of_rejected (n : ℕ) (hn : 0 < n) (t : List ℕ)
    (r : ℕ) (x : Fin r → ℝ)
    (hcell : CellEncloses n (cellBounds n t) (projectionVector r x))
    (hrej : rejected n (cellBounds n t) = true) : actualLossIntegrand r x = 0 :=
  actualLossIntegrand_eq_zero_of_not_domain r x
    (rejected_excludes_actualDensityDomain n hn t r x hcell hrej)

end GoldbachChowla.Certificate
