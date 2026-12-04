import GoldbachChowla.Analytic.SourceActualGridDecomposition
import GoldbachChowla.Analytic.SourceWeightLabelGrid

/-! Constant full-tuple labels on good moving boxes and a pointwise
positive envelope for the merged bad-box union.  Integer-product fibers
retain every prime tuple; the union is taken before the fiber is counted. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

def sourceActualGridLogBox (N D r : ℕ) (t : Fin (r+1) → ℕ) : SourceLogBox (r+1) :=
  sourcePrimeLogGridLogBox (sourcePrimeLogGridStep N D) t

def sourceActualGridGoodBoxes (s : Shell) (N D r : ℕ) : Finset (Fin (r+1) → ℕ) :=
  sourceWeightLabelGoodBoxes (sourceActualPrimeLogGridBoxes s N D r) (sourceActualGridLogBox N D r)

def sourceActualGridBadBoxes (s : Shell) (N D r : ℕ) : Finset (Fin (r+1) → ℕ) :=
  sourceWeightLabelBadBoxes (sourceActualPrimeLogGridBoxes s N D r) (sourceActualGridLogBox N D r)

def sourcePrimeGridCellCoefficient (N D r : ℕ) (t : Fin (r+1) → ℕ) : ℝ :=
  if h : (sourcePrimeGridTuples N D r t).Nonempty then
    sourceFullPrimeTupleLabel (Classical.choose h) else 0

def sourcePrimeGridPositiveFiber (N D r : ℕ) (t : Fin (r+1) → ℕ) (n : ℕ) : ℝ :=
  (((sourcePrimeGridTuples N D r t).filter (fun v => (∏ i, v i) = n)).card : ℝ)

def sourceActualGridBadTupleUnion (s : Shell) (N D r : ℕ) : Finset (Fin (r+1) → ℕ) :=
  (sourceActualGridBadBoxes s N D r).biUnion (sourcePrimeGridTuples N D r)

def sourceActualGridBadLabelFiber (s : Shell) (N D r n : ℕ) : ℝ :=
  ∑ v ∈ (sourceActualGridBadTupleUnion s N D r).filter (fun v => (∏ i, v i) = n),
    sourceFullPrimeTupleLabel v

def sourceActualGridBadPositiveFiber (s : Shell) (N D r n : ℕ) : ℝ :=
  (((sourceActualGridBadTupleUnion s N D r).filter (fun v => (∏ i, v i) = n)).card : ℝ)

theorem sourcePrimeGridTuples_logBox (N D r : ℕ) (t v : Fin (r+1) → ℕ)
    (hv : v ∈ sourcePrimeGridTuples N D r t) :
    (sourceActualGridLogBox N D r t).Contains (fun i => Real.log (v i : ℝ)) ∧
      0 < ∑ i, Real.log (v i : ℝ) := by
  refine ⟨sourcePrimeLogGridLogBox_contains _ t v (sourcePrimeGridTuples_axes N D r t v hv), ?_⟩
  simpa only [sourceLogTotal] using sourcePrimeTuple_logTotal_pos v
    (sourcePrimeGridTuples_prime N D r t v hv)

theorem sourcePrimeGridCellCoefficient_abs_le (N D r : ℕ) (t : Fin (r+1) → ℕ) :
    |sourcePrimeGridCellCoefficient N D r t| ≤ (2 : ℝ)^(r+1)*(16/5) := by
  unfold sourcePrimeGridCellCoefficient
  split_ifs
  · exact sourceCompositeWeightLabel_abs_le r _
  · simp only [abs_zero]
    positivity

theorem sourceFullPrimeTupleLabel_eq_cellCoefficient (s : Shell) (N D r : ℕ)
    (t v : Fin (r+1) → ℕ) (ht : t ∈ sourceActualGridGoodBoxes s N D r)
    (hv : v ∈ sourcePrimeGridTuples N D r t) :
    sourceFullPrimeTupleLabel v = sourcePrimeGridCellCoefficient N D r t := by
  have hne : (sourcePrimeGridTuples N D r t).Nonempty := ⟨v, hv⟩
  unfold sourcePrimeGridCellCoefficient
  rw [dif_pos hne]
  let w := Classical.choose hne
  have hw : w ∈ sourcePrimeGridTuples N D r t := Classical.choose_spec hne
  obtain ⟨hvbox, hvtotal⟩ := sourcePrimeGridTuples_logBox N D r t v hv
  obtain ⟨hwbox, hwtotal⟩ := sourcePrimeGridTuples_logBox N D r t w hw
  exact sourceCompositeWeightLabel_primeTuples_eq_on_goodBox
    (sourceActualPrimeLogGridBoxes s N D r) (sourceActualGridLogBox N D r) t ht v w
    (sourcePrimeGridTuples_prime N D r t v hv) (sourcePrimeGridTuples_prime N D r t w hw)
    hvbox hwbox hvtotal hwtotal

theorem sourcePrimeGridLabelFiber_good_eq_constant (s : Shell) (N D r n : ℕ)
    (t : Fin (r+1) → ℕ) (ht : t ∈ sourceActualGridGoodBoxes s N D r) :
    sourcePrimeGridLabelFiber N D r t n =
      sourcePrimeGridCellCoefficient N D r t * sourcePrimeGridPositiveFiber N D r t n := by
  unfold sourcePrimeGridLabelFiber sourcePrimeGridPositiveFiber
  calc
    _ = ∑ v ∈ (sourcePrimeGridTuples N D r t).filter (fun v => (∏ i, v i) = n),
        sourcePrimeGridCellCoefficient N D r t := by
      apply Finset.sum_congr rfl
      intro v hv
      exact sourceFullPrimeTupleLabel_eq_cellCoefficient s N D r t v ht (Finset.mem_filter.mp hv).1
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

theorem sourceActualGrid_bad_label_sum_eq_union (s : Shell) (N D r n : ℕ) (hN : 2 ≤ N) :
    (∑ t ∈ sourceActualGridBadBoxes s N D r, sourcePrimeGridLabelFiber N D r t n) =
      sourceActualGridBadLabelFiber s N D r n := by
  have hpair : (↑(sourceActualGridBadBoxes s N D r) : Set (Fin (r+1) → ℕ)).PairwiseDisjoint
      (sourcePrimeGridTuples N D r) := by
    intro t ht u hu htu
    exact sourcePrimeGridTuples_disjoint N D r hN t u htu
  unfold sourceActualGridBadLabelFiber sourceActualGridBadTupleUnion
  rw [Finset.sum_filter, Finset.sum_biUnion hpair]
  apply Finset.sum_congr rfl
  intro t ht
  exact Finset.sum_filter _ _

theorem sourceActualGridBadPositiveFiber_nonneg (s : Shell) (N D r n : ℕ) :
    0 ≤ sourceActualGridBadPositiveFiber s N D r n := Nat.cast_nonneg _

theorem sourceActualGridBadLabelFiber_abs_le (s : Shell) (N D r n : ℕ) :
    |sourceActualGridBadLabelFiber s N D r n| ≤
      ((2 : ℝ)^(r+1)*(16/5))*sourceActualGridBadPositiveFiber s N D r n := by
  unfold sourceActualGridBadLabelFiber sourceActualGridBadPositiveFiber
  calc
    _ ≤ ∑ v ∈ (sourceActualGridBadTupleUnion s N D r).filter (fun v => (∏ i, v i) = n),
        |sourceFullPrimeTupleLabel v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v ∈ (sourceActualGridBadTupleUnion s N D r).filter (fun v => (∏ i, v i) = n),
        (2 : ℝ)^(r+1)*(16/5) := Finset.sum_le_sum (fun v hv => sourceCompositeWeightLabel_abs_le r _)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

theorem sourceActiveGridLabelFiber_sum_eq_good_add_bad (s : Shell) (N D r n : ℕ)
    (hN : 2 ≤ N) :
    (∑ t ∈ sourceActualPrimeLogGridBoxes s N D r, sourcePrimeGridLabelFiber N D r t n) =
      (∑ t ∈ sourceActualGridGoodBoxes s N D r,
        sourcePrimeGridCellCoefficient N D r t * sourcePrimeGridPositiveFiber N D r t n) +
        sourceActualGridBadLabelFiber s N D r n := by
  have hpart : sourceActualGridGoodBoxes s N D r ∪ sourceActualGridBadBoxes s N D r =
      sourceActualPrimeLogGridBoxes s N D r := by
    ext t
    simp only [Finset.mem_union, sourceActualGridGoodBoxes, sourceActualGridBadBoxes,
      mem_sourceWeightLabelGoodBoxes_iff, mem_sourceWeightLabelBadBoxes_iff]
    tauto
  have hdis : Disjoint (sourceActualGridGoodBoxes s N D r) (sourceActualGridBadBoxes s N D r) :=
    sourceWeightLabelBoxes_disjoint _ _
  rw [← hpart, Finset.sum_union hdis, sourceActualGrid_bad_label_sum_eq_union s N D r n hN]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  exact sourcePrimeGridLabelFiber_good_eq_constant s N D r n t ht

def sourceActualGridGoodCoefficient (s : Shell) (N D n : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 2 6, ∑ t ∈ sourceActualGridGoodBoxes s N D r,
    sourcePrimeGridCellCoefficient N D r t * sourcePrimeGridPositiveFiber N D r t n

def sourceActualGridBadCoefficient (s : Shell) (N D n : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 2 6, sourceActualGridBadLabelFiber s N D r n

theorem sourceActivePrimeGridCoefficient_eq_good_add_bad (s : Shell) (N D n : ℕ) (hN : 2 ≤ N) :
    sourceActivePrimeGridCoefficient s N D n =
      sourceActualGridGoodCoefficient s N D n + sourceActualGridBadCoefficient s N D n := by
  unfold sourceActivePrimeGridCoefficient sourceActualGridGoodCoefficient sourceActualGridBadCoefficient
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  exact sourceActiveGridLabelFiber_sum_eq_good_add_bad s N D r n hN

theorem sourceActualGridBadCoefficient_abs_le (s : Shell) (N D n : ℕ) :
    |sourceActualGridBadCoefficient s N D n| ≤
      ∑ r ∈ Finset.Icc 2 6,
        ((2 : ℝ)^(r+1)*(16/5))*sourceActualGridBadPositiveFiber s N D r n := by
  unfold sourceActualGridBadCoefficient
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr =>
    sourceActualGridBadLabelFiber_abs_le s N D r n)

theorem sourceCompositeCoefficient_eq_good_add_bad_grid (s : Shell) (N D n : ℕ) (hN : 2 ≤ N) :
    sourceCompositeCoefficient s N n =
      if shellMem s N n then
        sourceActualGridGoodCoefficient s N D n + sourceActualGridBadCoefficient s N D n else 0 := by
  rw [sourceCompositeCoefficient_eq_active_grid s N D n hN,
    sourceActivePrimeGridCoefficient_eq_good_add_bad s N D n hN]

theorem actualSource_eq_prime_good_bad_grid (s : Shell) (N D n : ℕ) (hN : 2 ≤ N) :
    actualSource s N n =
      (if n.Coprime N ∧ shellMem s N n ∧ n.Prime then Real.log n else 0) +
      (if n.Coprime N ∧ shellMem s N n then Real.log n *
        (sourceActualGridGoodCoefficient s N D n + sourceActualGridBadCoefficient s N D n) else 0) := by
  rw [actualSource_eq_prime_add_active_grid s N D n hN,
    sourceActivePrimeGridCoefficient_eq_good_add_bad s N D n hN]

end GoldbachChowla
