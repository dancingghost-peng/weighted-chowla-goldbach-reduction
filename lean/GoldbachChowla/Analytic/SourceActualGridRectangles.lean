import GoldbachChowla.Analytic.SourcePrimeRectangleUnitProjection
import GoldbachChowla.Analytic.SourcePrimeGridFiberSplit
import GoldbachChowla.Analytic.SourceActiveRectangularBV
import GoldbachChowla.Analytic.SourcePrefixCuts

/-! Actual moving-grid positive integer fibers are exactly the literal
masked prime rectangles.  The grouped predicate is only target coprimality;
the complete full-tuple label is handled by the separate good/bad partition. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

def sourceActualGridRectangleSource (D r : ℕ) (t : Fin (r+1) → ℕ) : Source :=
  fun N n => sourcePrimeRectangleSource (sourceActivePrimeGridGroupedAxes N D r t)
    (fun x => ∀ i, (x i).Coprime N)
    (sourcePrimeLogGridAxis (sourcePrimeLogGridStep N D) (t (Fin.last r)))
    (sourcePrimeLogGridGroupedUpper (sourcePrimeLogGridStep N D) t)
    (sourcePrimeLogGridLastUpper (sourcePrimeLogGridStep N D) t) N n

theorem sourceActualGridRectangleSource_eq_positive_fiber (N D r n : ℕ)
    (t : Fin (r+1) → ℕ) :
    sourceActualGridRectangleSource D r t N n =
      if n.Coprime N then sourcePrimeGridPositiveFiber N D r t n else 0 := by
  have hJ : sourcePrimeLogGridAxis (sourcePrimeLogGridStep N D) (t (Fin.last r)) ⊆
      Finset.Icc 1 (sourcePrimeLogGridLastUpper (sourcePrimeLogGridStep N D) t) := by
    intro p hp
    exact Finset.mem_Icc.mpr
      ⟨sourcePrimeLogGridAxis_mem_pos _ _ _ hp, (Finset.mem_Ioc.mp hp).2⟩
  have hprod : ∀ x ∈ sourcePrimeRectangleFreeTuples
      (sourceActivePrimeGridGroupedAxes N D r t) (fun _ => True),
      (∏ i, x i) ≤ sourcePrimeLogGridGroupedUpper (sourcePrimeLogGridStep N D) t := by
    intro x hx
    simp only [sourcePrimeRectangleFreeTuples, Finset.mem_filter] at hx
    have haxes := Fintype.mem_piFinset.mp hx.1
    apply Finset.prod_le_prod
    intro i hi
    exact (Finset.mem_Ioc.mp (haxes i)).2
  have hfree : sourcePrimeRectangleFreeTuples (sourceActivePrimeGridGroupedAxes N D r t)
      (fun _ => True) = Fintype.piFinset
        (fun i : Fin r => sourcePrimeLogGridPrimeAxis N D (t i.castSucc)) := by
    ext x
    simp only [sourcePrimeRectangleFreeTuples, sourceActivePrimeGridGroupedAxes,
      sourcePrimeLogGridPrimeAxis, Fintype.mem_piFinset, Finset.mem_filter, and_true]
    constructor
    · rintro ⟨haxes, hprime⟩
      exact fun i => ⟨haxes i, hprime i⟩
    · intro h
      exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  unfold sourceActualGridRectangleSource
  rw [sourcePrimeRectangleSource_eq_unit_tuple_sum _ N _ _ n _ hJ hprod]
  by_cases hn : n.Coprime N
  · rw [ite_eq_left hn, ite_eq_left hn]
    rw [sourcePrimeGridPositiveFiber_eq_split_sum N D r n t, hfree]
    apply Finset.sum_congr rfl
    intro x hx
    unfold sourcePrimeLogGridPrimeAxis
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hp' : p.Prime <;> by_cases hprod' : (∏ i, x i)*p = n <;> simp [hp', hprod']
  · rw [ite_eq_right hn, ite_eq_right hn]

theorem sourceActualGridRectangleSource_nonneg (N D r n : ℕ) (t : Fin (r+1) → ℕ) :
    0 ≤ sourceActualGridRectangleSource D r t N n := by
  rw [sourceActualGridRectangleSource_eq_positive_fiber]
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

theorem sourceActualGridRectangleSource_prefixMax_le (N D r q : ℕ)
    (t : Fin (r+1) → ℕ) (hq : 0 < q) (hcop : q.Coprime N) :
    unitSampleSourcePrefixMaxError (sourceActualGridRectangleSource D r t) N q ≤
      sourcePrimeProductPrefixDiscrepancyMax (sourceActivePrimeGridGroupedAxes N D r t)
        (fun x => ∀ i, (x i).Coprime N) N
        (sourcePrimeLogGridAxis (sourcePrimeLogGridStep N D) (t (Fin.last r)))
        N 0 0 (sourcePrimeLogGridGroupedUpper (sourcePrimeLogGridStep N D) t)
          (sourcePrimeLogGridLastUpper (sourcePrimeLogGridStep N D) t) q := by
  rw [unitSampleSourcePrefixMaxError_congr_at_target (sourceActualGridRectangleSource D r t)
    (sourcePrimeRectangleSource (sourceActivePrimeGridGroupedAxes N D r t)
      (fun x => ∀ i, (x i).Coprime N)
      (sourcePrimeLogGridAxis (sourcePrimeLogGridStep N D) (t (Fin.last r)))
      (sourcePrimeLogGridGroupedUpper (sourcePrimeLogGridStep N D) t)
      (sourcePrimeLogGridLastUpper (sourcePrimeLogGridStep N D) t)) N q (fun n => rfl)]
  exact sourcePrimeRectangleSource_prefixMax_le _ _ _ _ _ _ _ hq hcop

end GoldbachChowla
