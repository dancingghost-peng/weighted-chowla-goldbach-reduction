import GoldbachChowla.Analytic.SourceFiniteGridEnvelope
import GoldbachChowla.Analytic.FiniteAbel

/-! A logarithmic weight costs one logarithm in the literal unit-sample
maximal-prefix error.  This is a finite Abel estimate with the same
progression and the same finite unit center throughout. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

theorem source_abs_sum_log_mul_le_of_prefix_bound (a : ℕ → ℝ) (N Y : ℕ)
    (hY : Y ≤ N) (E : ℝ) (hE : 0 ≤ E)
    (hpref : ∀ y ≤ Y, |∑ n ∈ Finset.Icc 1 y, a n| ≤ E) :
    |∑ n ∈ Finset.Icc 1 Y, a n * Real.log n| ≤ 2*E*Real.log N := by
  let w : ℕ → ℝ := fun n => max 0 (Real.log N - Real.log n)
  have hLN : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hlog (n : ℕ) (hn : n ∈ Finset.Icc 1 Y) :
      Real.log (n : ℝ) ≤ Real.log N := by
    have hi := Finset.mem_Icc.mp hn
    exact Real.log_le_log (by exact_mod_cast hi.1)
      (by exact_mod_cast hi.2.trans hY)
  have hw (n : ℕ) (hn : n ∈ Finset.Icc 1 Y) :
      w n = Real.log N - Real.log n := max_eq_right (sub_nonneg.mpr (hlog n hn))
  have hanti : AntitoneOn w (Set.Icc 1 Y) := by
    intro n hn m hm hnm
    apply max_le_max_left
    apply sub_le_sub_left
    exact Real.log_le_log (by exact_mod_cast hn.1) (by exact_mod_cast hnm)
  have hAbel := abs_sum_Icc_mul_le_of_abs_prefix_le a w Y E hpref
    (fun n => le_max_left _ _) hanti
  have hidentity :
      (∑ n ∈ Finset.Icc 1 Y, a n * Real.log n) =
        Real.log N * (∑ n ∈ Finset.Icc 1 Y, a n) -
          ∑ n ∈ Finset.Icc 1 Y, a n * w n := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    rw [hw n hn]
    ring
  rw [hidentity]
  calc
    _ ≤ |Real.log N * (∑ n ∈ Finset.Icc 1 Y, a n)| +
        |∑ n ∈ Finset.Icc 1 Y, a n * w n| := abs_sub _ _
    _ ≤ Real.log N * E + E * Real.log N := by
      apply add_le_add
      · rw [abs_mul, abs_of_nonneg hLN]
        exact mul_le_mul_of_nonneg_left (hpref Y le_rfl) hLN
      · simpa only [w, Nat.cast_one, Real.log_one, sub_zero, max_eq_right hLN] using hAbel
    _ = _ := by ring

def sourceUnitPrefixRow (F : Source) (N q n : ℕ) : ℝ :=
  (if q ∣ N-n then F N n else 0) -
    (if n.Coprime q then F N n else 0)/(q.totient : ℝ)

theorem sourceUnitPrefixRow_sum (F : Source) (N q y : ℕ) :
    (∑ n ∈ Finset.Icc 1 y, sourceUnitPrefixRow F N q n) =
      unitSampleSourcePrefixDiscrepancy F N q y := by
  unfold sourceUnitPrefixRow unitSampleSourcePrefixDiscrepancy fullSourceProgressionPrefix
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_filter]

theorem unitSampleSourcePrefixDiscrepancy_log_weight (F : Source) (N q y : ℕ) :
    unitSampleSourcePrefixDiscrepancy (fun N n => F N n * Real.log n) N q y =
      ∑ n ∈ Finset.Icc 1 y, sourceUnitPrefixRow F N q n * Real.log n := by
  rw [← sourceUnitPrefixRow_sum]
  apply Finset.sum_congr rfl
  intro n hn
  unfold sourceUnitPrefixRow
  split_ifs <;> ring

theorem unitSampleSourcePrefixMaxError_log_weight_le (F : Source) (N q : ℕ) :
    unitSampleSourcePrefixMaxError (fun N n => F N n * Real.log n) N q ≤
      2 * unitSampleSourcePrefixMaxError F N q * Real.log N := by
  apply unitSampleSourcePrefixMaxError_le_of_prefix_bound
  intro Y hY
  rw [unitSampleSourcePrefixDiscrepancy_log_weight]
  apply source_abs_sum_log_mul_le_of_prefix_bound _ N Y hY _
    (unitSampleSourcePrefixMaxError_nonneg F N q)
  intro y hy
  rw [sourceUnitPrefixRow_sum]
  exact abs_unitSampleSourcePrefixDiscrepancy_le_max F N q y (hy.trans hY)

end GoldbachChowla
