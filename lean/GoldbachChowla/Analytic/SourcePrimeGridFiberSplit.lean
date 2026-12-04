import GoldbachChowla.Analytic.SourceActualGridLabelPartition

/-! The full positive grid fiber, split only by the literal snoc
bijection. No ordering, coagulation, or cross-axis predicate is inserted
in the grouped axis. Target-unit masks can subsequently be projected from
the product by an exact coprimality identity. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

theorem sourcePrimeGridPositiveFiber_eq_split_sum (N D r n : ℕ) (t : Fin (r+1) → ℕ) :
    sourcePrimeGridPositiveFiber N D r t n =
      ∑ x ∈ Fintype.piFinset (fun i : Fin r => sourcePrimeLogGridPrimeAxis N D (t i.castSucc)),
        ∑ p ∈ sourcePrimeLogGridPrimeAxis N D (t (Fin.last r)),
          if (∏ i, x i)*p = n then (1 : ℝ) else 0 := by
  have hcard : sourcePrimeGridPositiveFiber N D r t n =
      ∑ v ∈ sourcePrimeGridTuples N D r t, if (∏ i, v i) = n then (1 : ℝ) else 0 := by
    unfold sourcePrimeGridPositiveFiber
    calc
      _ = ∑ v ∈ (sourcePrimeGridTuples N D r t).filter (fun v => (∏ i, v i) = n),
          (1 : ℝ) := by simp
      _ = _ := Finset.sum_filter _ _
  rw [hcard, ← Finset.sum_product']
  apply Finset.sum_bij (fun v hv => (Fin.init v, v (Fin.last r)))
  · intro v hv
    apply Finset.mem_product.mpr
    refine ⟨Fintype.mem_piFinset.mpr ?_, Fintype.mem_piFinset.mp hv (Fin.last r)⟩
    intro i
    exact Fintype.mem_piFinset.mp hv i.castSucc
  · intro v hv w hw h
    have hi := congrArg Prod.fst h
    have hl := congrArg Prod.snd h
    dsimp only at hi hl
    calc
      v = (Fin.snoc (Fin.init v) (v (Fin.last r)) : Fin (r+1) → ℕ) := (Fin.snoc_init_self v).symm
      _ = (Fin.snoc (Fin.init w) (w (Fin.last r)) : Fin (r+1) → ℕ) := by rw [hi, hl]
      _ = w := Fin.snoc_init_self w
  · intro z hz
    obtain ⟨hx, hp⟩ := Finset.mem_product.mp hz
    refine ⟨(Fin.snoc z.1 z.2 : Fin (r+1) → ℕ), Fintype.mem_piFinset.mpr ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using hp
      · simpa only [Fin.snoc_castSucc] using Fintype.mem_piFinset.mp hx j
    · simp only [Fin.init_snoc, Fin.snoc_last]
  · intro v hv
    change (if (∏ i, v i) = n then (1 : ℝ) else 0) =
      if (∏ i : Fin r, (Fin.init v) i)*v (Fin.last r) = n then 1 else 0
    have hprod : (∏ i, v i) = (∏ i : Fin r, (Fin.init v) i)*v (Fin.last r) := by
      simpa only [Fin.init] using Fin.prod_univ_castSucc v
    by_cases h : (∏ i, v i) = n
    · have h' : (∏ i : Fin r, (Fin.init v) i)*v (Fin.last r) = n := hprod.symm.trans h
      simp only [ite_eq_left h, ite_eq_left h']
    · have h' : (∏ i : Fin r, (Fin.init v) i)*v (Fin.last r) ≠ n := fun hh => h (hprod.trans hh)
      simp only [ite_eq_right h, ite_eq_right h']

end GoldbachChowla
