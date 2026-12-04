import GoldbachChowla.Analytic.SourcePrimeCellMass
import GoldbachChowla.Certificate.SelectedArithmeticLeaves

/-! Finite geometric payments for a positive-charge arithmetic leaf.
The remaining-prime power range is proved from the leaf's own budget.
Only cells containing a rough arithmetic point need to be retained. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

theorem sourceCell_index_sum (r : ℕ) (t : List ℕ) (ht : t.length = r) :
    (∑ i : Fin r, t.getD i 0) = t.sum := by
  subst r
  have hlist : List.ofFn (fun i : Fin t.length => t.getD i 0) = t := by
    calc
      _ = List.ofFn (fun i : Fin t.length => t[i.val]) := by
        congr 1
        funext i
        exact List.getD_eq_getElem t 0 i.isLt
      _ = t := List.ofFn_getElem
  simpa only [List.sum_ofFn] using congrArg List.sum hlist

theorem sourceCellUpper_sum (m r : ℕ) (t : List ℕ) (ht : t.length = r) :
    (∑ i, sourceCellUpper m r t i) = ((t.sum : ℝ) + r) / m := by
  unfold sourceCellUpper
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [← Nat.cast_sum, sourceCell_index_sum r t ht]

theorem sourceCellUpper_sum_le_power_range (m r : ℕ) (t : List ℕ)
    (hm : 128 ≤ m) (hr : r ≤ 6) (ht : t.length = r)
    (hbudget : t.sum + t.getLastD 0 < m) (hlast : m ≤ 8 * t.getLastD 0) :
    (∑ i, sourceCellUpper m r t i) ≤ (15 / 16 : ℝ) := by
  rw [sourceCellUpper_sum m r t ht]
  have hmR : (128 : ℝ) ≤ m := by exact_mod_cast hm
  have hrR : (r : ℝ) ≤ 6 := by exact_mod_cast hr
  have hbR : (t.sum : ℝ) + (t.getLastD 0 : ℝ) < m := by exact_mod_cast hbudget
  have hlR : (m : ℝ) ≤ 8 * (t.getLastD 0 : ℝ) := by exact_mod_cast hlast
  apply (div_le_iff₀ (by linarith : (0 : ℝ) < m)).mpr
  linarith

theorem sourceCell_nat_lower_of_rough_point (m r : ℕ) (t : List ℕ)
    (hm : 0 < m) (hdiv : 8 ∣ m) (x : Fin r → ℝ)
    (hx : x ∈ Certificate.halfOpenProjectionCell m r t)
    (hrough : ∀ i, (1 / 8 : ℝ) < x i) :
    ∀ i : Fin r, m / 8 ≤ t.getD i 0 := by
  have hcoords := (Certificate.mem_halfOpenProjectionCell_iff m hm r t x).mp hx
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hdivR : ((m / 8 : ℕ) : ℝ) * 8 = m := by
    exact_mod_cast Nat.div_mul_cancel hdiv
  intro i
  by_contra hi
  have hiNat : t.getD i 0 + 1 ≤ m / 8 := by omega
  have hiR : (t.getD i 0 : ℝ) + 1 ≤ ((m / 8 : ℕ) : ℝ) := by exact_mod_cast hiNat
  have hscale := mul_lt_mul_of_pos_left (hrough i) hmR
  nlinarith only [hscale, (hcoords i).2, hdivR, hiR]

theorem sourceCell_last_eighth_of_lower (m r : ℕ) (t : List ℕ)
    (hr : 0 < r) (ht : t.length = r) (hdiv : 8 ∣ m)
    (hlower : ∀ i : Fin r, m / 8 ≤ t.getD i 0) :
    m ≤ 8 * t.getLastD 0 := by
  have hh := hlower ⟨r - 1, by omega⟩
  change m / 8 ≤ t.getD (r - 1) 0 at hh
  rw [Certificate.getLastD_eq_getD_pred_length, ht]
  have hmul := Nat.mul_le_mul_left 8 hh
  have hdivNat := Nat.div_mul_cancel hdiv
  omega

theorem sourceCell_lower_pos_of_eighth (m r : ℕ) (t : List ℕ)
    (hm : 128 ≤ m) (hlower : ∀ i : Fin r, m / 8 ≤ t.getD i 0) :
    ∀ i : Fin r, 0 < (t.getD i 0 : ℝ) / m := by
  intro i
  have hi := hlower i
  apply div_pos
  · exact_mod_cast (show 0 < t.getD i 0 by omega)
  · exact_mod_cast (show 0 < m by omega)

/-- Pure finite metadata supplies every geometric premise of the literal
cell-mass theorem. No prime-distribution or source-mass estimate occurs. -/
theorem sourceCell_positive_leaf_geometry (m r : ℕ) (t : List ℕ)
    (hm : 128 ≤ m) (hr : 0 < r) (hr6 : r ≤ 6) (ht : t.length = r)
    (hdiv : 8 ∣ m) (hlower : ∀ i : Fin r, m / 8 ≤ t.getD i 0)
    (hc : 0 < Certificate.cellCharge m t) :
    (∀ i : Fin r, 0 < (t.getD i 0 : ℝ) / m) ∧
      (∑ i, sourceCellUpper m r t i) ≤ (15 / 16 : ℝ) := by
  exact ⟨sourceCell_lower_pos_of_eighth m r t hm hlower,
    sourceCellUpper_sum_le_power_range m r t hm hr6 ht
      (Certificate.cellCharge_pos_strict_budget m t hc)
      (sourceCell_last_eighth_of_lower m r t hr ht hdiv hlower)⟩

end GoldbachChowla
