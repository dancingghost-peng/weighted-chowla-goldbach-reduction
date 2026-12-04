import GoldbachChowla.Analytic.SourceActivePrimeGrid
import GoldbachChowla.Analytic.SourceWeightLabelFaces

/-! Exact finite reconstruction of the signed composite coefficient.
The logarithm, shell, and target-unit projection are outside the full
prime-tuple label.  Repeated and unordered prime tuples have label zero;
they are never hidden in a grouped-axis predicate. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

def sourceCompositeCoefficient (s : Shell) (N n : ℕ) : ℝ := -unprojectedCompositeLoss s N n

def sourceActualCompositeCoefficient (s : Shell) (N n : ℕ) : ℝ :=
  if n.Coprime N then sourceCompositeCoefficient s N n else 0

def sourceFullPrimeTupleLabel {r : ℕ} (v : Fin (r+1) → ℕ) : ℝ :=
  sourceCompositeWeightLabel r
    (sourcePrimeTupleCoordinates (fun i => v i.castSucc) (v (Fin.last r)))

def sourceAllPrimeTuples (N r : ℕ) : Finset (Fin (r+1) → ℕ) :=
  Fintype.piFinset (fun _ : Fin (r+1) => PrimeHarmonic.primesUpTo N)

def sourceAllFreePrimeSigmaTuples (N : ℕ) : Finset (Σ r : ℕ, Fin (r+1) → ℕ) :=
  (Finset.Icc 2 6).sigma (sourceAllPrimeTuples N)

def sourceFreePrimeSigmaJoin (z : Σ r : ℕ, Fin (r+1) → ℕ) : Σ k : ℕ, Fin k → ℕ :=
  ⟨z.1+1, z.2⟩

def sourceCompositeFreePrimeCarrier (s : Shell) (N : ℕ) :
    Finset (Σ r : ℕ, Fin (r+1) → ℕ) :=
  (sourceAllFreePrimeSigmaTuples N).filter
    (fun z => sourceFreePrimeSigmaJoin z ∈ unprojectedCompositePrimeTuples s N)

theorem sourceFreePrimeSigmaJoin_injective : Function.Injective sourceFreePrimeSigmaJoin := by
  rintro ⟨r, v⟩ ⟨l, w⟩ h
  have hrl : r = l := by
    have hfst := congrArg Sigma.fst h
    change r+1 = l+1 at hfst
    omega
  subst l
  have hvw : v = w := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  subst w
  rfl

theorem sourceAllPrimeTuples_prime (N r : ℕ) (v : Fin (r+1) → ℕ)
    (hv : v ∈ sourceAllPrimeTuples N r) : ∀ i, (v i).Prime :=
  fun i => (PrimeHarmonic.mem_primesUpTo.mp (Fintype.mem_piFinset.mp hv i)).1

theorem sourceAllPrimeTuples_le (N r : ℕ) (v : Fin (r+1) → ℕ)
    (hv : v ∈ sourceAllPrimeTuples N r) : ∀ i, v i ≤ N :=
  fun i => (PrimeHarmonic.mem_primesUpTo.mp (Fintype.mem_piFinset.mp hv i)).2

theorem sourcePrimeTuple_shell_factor_le_target {r : ℕ} (s : Shell) (N : ℕ)
    (hN : 0 < N) (v : Fin (r+1) → ℕ) (hp : ∀ i, (v i).Prime)
    (hJ : shellMem s N (∏ i, v i)) : ∀ i, v i ≤ N := by
  have hn : 0 < ∏ i, v i := Finset.prod_pos (fun i hi => (hp i).pos)
  intro i
  exact (Nat.le_of_dvd hn (Finset.dvd_prod_of_mem v (Finset.mem_univ i))).trans
    (shellMem_lt_target s hN hJ).le

theorem sourceCompositeCoefficient_source_identity (s : Shell) (N n : ℕ) :
    unprojectedSource s N n =
      (if shellMem s N n ∧ n.Prime then Real.log n else 0) +
        Real.log n * sourceCompositeCoefficient s N n := by
  rw [unprojectedSource_eq_prime_sub_compositeLoss]
  unfold sourceCompositeCoefficient
  ring

theorem sourceActualCompositeCoefficient_source_identity (s : Shell) (N n : ℕ) :
    actualSource s N n =
      (if n.Coprime N ∧ shellMem s N n ∧ n.Prime then Real.log n else 0) +
        Real.log n * sourceActualCompositeCoefficient s N n := by
  rw [actualSource_eq_unitProjected_unprojected, sourceCompositeCoefficient_source_identity]
  by_cases hu : n.Coprime N
  · rw [if_pos hu, sourceActualCompositeCoefficient, if_pos hu]
    by_cases hp : shellMem s N n ∧ n.Prime
    · rw [if_pos hp, if_pos ⟨hu, hp⟩]
    · rw [if_neg hp, if_neg (fun h => hp h.2)]
  · rw [if_neg hu, sourceActualCompositeCoefficient, if_neg hu,
      if_neg (fun h => hu h.1)]
    simp only [mul_zero, zero_add]

theorem sourceFullPrimeTupleLabel_eq_zero_of_not_strict {r : ℕ}
    (v : Fin (r+1) → ℕ) (hp : ∀ i, (v i).Prime) (hs : ¬ StrictMono v) :
    sourceFullPrimeTupleLabel v = 0 := by
  by_contra h
  exact hs (sourceCompositeWeightLabel_primeTuple_nonzero_strict v hp h)

theorem sourceCompositeCoefficient_strictMask_eq_label {r : ℕ}
    (s : Shell) (N : ℕ) (hr : 1 ≤ r) (v : Fin (r+1) → ℕ)
    (hp : ∀ i, (v i).Prime) :
    (if StrictMono v then sourceCompositeCoefficient s N (∏ i, v i) else 0) =
      if shellMem s N (∏ i, v i) then sourceFullPrimeTupleLabel v else 0 := by
  have hn : 1 < ∏ i, v i := by
    simpa only [sourcePrimeTuple_split_product] using sourcePrimeTupleProduct_gt_one
      (fun i : Fin r => v i.castSucc) (v (Fin.last r)) (fun i => hp i.castSucc) (hp (Fin.last r))
  have hlog : Real.log ((∏ i, v i : ℕ) : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hn)).ne'
  apply mul_left_cancel₀ hlog
  have hsource := strictMaskedUnprojectedSource_eq_shell_log_mul_label s N hr v hp
  have hleft : (if StrictMono v then unprojectedSource s N (∏ i, v i) else 0) =
      Real.log ((∏ i, v i : ℕ) : ℝ) *
        (if StrictMono v then sourceCompositeCoefficient s N (∏ i, v i) else 0) := by
    by_cases hs : StrictMono v
    · have hcomp := sourceStrictPrimeTuple_composite hr v hp hs
      rw [if_pos hs, if_pos hs, sourceCompositeCoefficient_source_identity]
      simp only [hcomp, and_false, ite_false, zero_add]
    · simp only [if_neg hs, mul_zero]
  rw [hleft] at hsource
  simpa only [sourceFullPrimeTupleLabel, mul_ite, mul_zero] using hsource

theorem sourceStrictPrimeTuple_mem_actual_of_loss_ne_zero {r : ℕ}
    (s : Shell) (N : ℕ) (v : Fin (r+1) → ℕ) (hp : ∀ i, (v i).Prime)
    (hs : StrictMono v) (hLoss : unprojectedCompositeLoss s N (∏ i, v i) ≠ 0)
    (hnN : (∏ i, v i) ≤ N) :
    (⟨r+1, v⟩ : Σ k : ℕ, Fin k → ℕ) ∈ unprojectedCompositePrimeTuples s N := by
  let n := ∏ i, v i
  let t : Σ k : ℕ, Fin k → ℕ := ⟨r+1,v⟩
  let c := sourceCanonicalPrimeSigmaTuple n
  have hn : 0 < n := Finset.prod_pos (fun i hi => (hp i).pos)
  have hc : c ∈ unprojectedCompositePrimeTuples s N :=
    Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, hnN⟩, hLoss⟩, rfl⟩
  have hprime : ∀ z ∈ ({t,c} : Finset (Σ k : ℕ, Fin k → ℕ)), ∀ i, (z.2 i).Prime := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hp
    · have hz' : z = c := Finset.mem_singleton.mp hz
      subst z
      exact sourceCanonicalPrimeTuple_prime n
  have hstrict : ∀ z ∈ ({t,c} : Finset (Σ k : ℕ, Fin k → ℕ)), StrictMono z.2 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hs
    · have hz' : z = c := Finset.mem_singleton.mp hz
      subst z
      exact unprojectedCompositePrimeTuples_strictMono s N c hc
  have heq : t = c := sourceStrictPrimeSigmaTuples_product_injOn {t,c} hprime hstrict
    (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    (by exact (sourceCanonicalPrimeSigmaTuple_product n hn.ne').symm)
  change t ∈ unprojectedCompositePrimeTuples s N
  rw [heq]
  exact hc

theorem sourcePrimeTuple_mem_actual_of_shell_label_nonzero {r : ℕ}
    (s : Shell) (N : ℕ) (hN : 0 < N) (hr : 1 ≤ r)
    (v : Fin (r+1) → ℕ) (hp : ∀ i, (v i).Prime)
    (hJ : shellMem s N (∏ i, v i)) (hlabel : sourceFullPrimeTupleLabel v ≠ 0) :
    (⟨r+1,v⟩ : Σ k : ℕ, Fin k → ℕ) ∈ unprojectedCompositePrimeTuples s N := by
  have hs := sourceCompositeWeightLabel_primeTuple_nonzero_strict v hp hlabel
  have hcoeff := sourceCompositeCoefficient_strictMask_eq_label s N hr v hp
  rw [if_pos hs, if_pos hJ] at hcoeff
  have hLoss : unprojectedCompositeLoss s N (∏ i, v i) ≠ 0 := by
    intro hz
    apply hlabel
    rw [← hcoeff, sourceCompositeCoefficient, hz, neg_zero]
  have hnN := (shellMem_lt_target s hN hJ).le
  exact sourceStrictPrimeTuple_mem_actual_of_loss_ne_zero s N v hp hs hLoss hnN

theorem sourceCompositeFreePrimeCarrier_image (s : Shell) (N : ℕ) :
    (sourceCompositeFreePrimeCarrier s N).image sourceFreePrimeSigmaJoin =
      unprojectedCompositePrimeTuples s N := by
  ext t
  constructor
  · intro ht
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
    exact (Finset.mem_filter.mp hz).2
  · intro ht
    obtain ⟨r, hr, x, q, hsplit⟩ := unprojectedCompositePrimeTuples_split s N t ht
    let v : Fin (r+1) → ℕ := Fin.snoc x q
    have hv : (⟨r+1,v⟩ : Σ k : ℕ, Fin k → ℕ) ∈ unprojectedCompositePrimeTuples s N := by
      rw [← hsplit]
      exact ht
    refine Finset.mem_image.mpr ⟨⟨r,v⟩, Finset.mem_filter.mpr ⟨?_, hv⟩, hsplit.symm⟩
    apply Finset.mem_sigma.mpr
    refine ⟨hr, Fintype.mem_piFinset.mpr ?_⟩
    intro i
    exact PrimeHarmonic.mem_primesUpTo.mpr
      ⟨unprojectedCompositePrimeTuples_prime s N ⟨r+1,v⟩ hv i,
        unprojectedCompositePrimeTuples_factor_le_target s N ⟨r+1,v⟩ hv i⟩

theorem sourceCompositeCoefficient_sum_eq_canonical (s : Shell) (N : ℕ) (W : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 N, W n * sourceCompositeCoefficient s N n) =
      ∑ t ∈ unprojectedCompositePrimeTuples s N,
        W (sourcePrimeSigmaProduct t) * sourceCompositeCoefficient s N (sourcePrimeSigmaProduct t) := by
  have hfilter : (∑ n ∈ Finset.Icc 1 N, W n * sourceCompositeCoefficient s N n) =
      ∑ n ∈ unprojectedCompositeIntegerCarrier s N, W n * sourceCompositeCoefficient s N n := by
    rw [unprojectedCompositeIntegerCarrier, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hLoss : unprojectedCompositeLoss s N n = 0 <;>
      simp only [hLoss, ne_eq, not_true_eq_false, not_false_eq_true, ite_false, ite_true,
        sourceCompositeCoefficient, neg_zero, mul_zero]
  rw [hfilter, ← unprojectedCompositePrimeTuples_image_product]
  exact sourceStrictPrimeSigmaTuples_sum_image _
    (unprojectedCompositePrimeTuples_prime s N)
    (unprojectedCompositePrimeTuples_strictMono s N) _

theorem sourceCompositeCoefficient_sum_eq_all_prime_tuples (s : Shell) (N : ℕ)
    (hN : 0 < N) (W : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 N, W n * sourceCompositeCoefficient s N n) =
      ∑ r ∈ Finset.Icc 2 6, ∑ v ∈ sourceAllPrimeTuples N r,
        W (∏ i, v i) * (if shellMem s N (∏ i, v i) then sourceFullPrimeTupleLabel v else 0) := by
  rw [sourceCompositeCoefficient_sum_eq_canonical, ← sourceCompositeFreePrimeCarrier_image]
  rw [Finset.sum_image sourceFreePrimeSigmaJoin_injective.injOn]
  rw [sourceCompositeFreePrimeCarrier, Finset.sum_filter]
  have hsum : (∑ z ∈ sourceAllFreePrimeSigmaTuples N,
      if sourceFreePrimeSigmaJoin z ∈ unprojectedCompositePrimeTuples s N
      then W (∏ i, z.2 i) * sourceCompositeCoefficient s N (∏ i, z.2 i) else 0) =
      ∑ z ∈ sourceAllFreePrimeSigmaTuples N,
        W (∏ i, z.2 i) * (if shellMem s N (∏ i, z.2 i) then sourceFullPrimeTupleLabel z.2 else 0) := by
    apply Finset.sum_congr rfl
    intro z hz
    obtain ⟨hr, hv⟩ := Finset.mem_sigma.mp hz
    have hp := sourceAllPrimeTuples_prime N z.1 z.2 hv
    have hr1 : 1 ≤ z.1 := by have := (Finset.mem_Icc.mp hr).1; omega
    by_cases ha : sourceFreePrimeSigmaJoin z ∈ unprojectedCompositePrimeTuples s N
    · have hs := unprojectedCompositePrimeTuples_strictMono s N (sourceFreePrimeSigmaJoin z) ha
      change StrictMono z.2 at hs
      have h := sourceCompositeCoefficient_strictMask_eq_label s N hr1 z.2 hp
      rw [if_pos hs] at h
      simp only [if_pos ha, h]
    · have hzlabel : (if shellMem s N (∏ i, z.2 i) then sourceFullPrimeTupleLabel z.2 else 0) = 0 := by
        by_cases hJ : shellMem s N (∏ i, z.2 i)
        · rw [if_pos hJ]
          by_contra hlabel
          exact ha (sourcePrimeTuple_mem_actual_of_shell_label_nonzero s N hN hr1 z.2 hp hJ hlabel)
        · exact if_neg hJ
      simp only [if_neg ha, hzlabel, mul_zero]
  change (∑ z ∈ sourceAllFreePrimeSigmaTuples N,
    if sourceFreePrimeSigmaJoin z ∈ unprojectedCompositePrimeTuples s N
    then W (∏ i, z.2 i) * sourceCompositeCoefficient s N (∏ i, z.2 i) else 0) = _
  rw [hsum, sourceAllFreePrimeSigmaTuples, Finset.sum_sigma]

def sourcePrimeGridTuples (N D r : ℕ) (t : Fin (r+1) → ℕ) : Finset (Fin (r+1) → ℕ) :=
  Fintype.piFinset (fun i => sourcePrimeLogGridPrimeAxis N D (t i))

def sourceFullTupleGridIndex {r : ℕ} (N D : ℕ) (v : Fin (r+1) → ℕ) : Fin (r+1) → ℕ :=
  fun i => sourcePrimeLogGridIndex (sourcePrimeLogGridStep N D) (v i)

theorem sourcePrimeGridTuples_prime (N D r : ℕ) (t v : Fin (r+1) → ℕ)
    (hv : v ∈ sourcePrimeGridTuples N D r t) : ∀ i, (v i).Prime :=
  fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hv i)).2

theorem sourcePrimeGridTuples_axes (N D r : ℕ) (t v : Fin (r+1) → ℕ)
    (hv : v ∈ sourcePrimeGridTuples N D r t) :
    ∀ i, v i ∈ sourcePrimeLogGridAxis (sourcePrimeLogGridStep N D) (t i) :=
  fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hv i)).1

theorem sourceFullTupleGridIndex_eq_of_mem (N D r : ℕ) (hN : 2 ≤ N)
    (t v : Fin (r+1) → ℕ) (hv : v ∈ sourcePrimeGridTuples N D r t) :
    sourceFullTupleGridIndex N D v = t := by
  funext i
  exact sourcePrimeLogGridIndex_eq_of_mem _ (sourcePrimeLogGridStep_pos N D hN) _ _
    (sourcePrimeGridTuples_axes N D r t v hv i)

theorem sourcePrimeGridTuples_disjoint (N D r : ℕ) (hN : 2 ≤ N)
    (t u : Fin (r+1) → ℕ) (htu : t ≠ u) :
    Disjoint (sourcePrimeGridTuples N D r t) (sourcePrimeGridTuples N D r u) := by
  apply Finset.disjoint_left.mpr
  intro v hvt hvu
  exact htu ((sourceFullTupleGridIndex_eq_of_mem N D r hN t v hvt).symm.trans
    (sourceFullTupleGridIndex_eq_of_mem N D r hN u v hvu))

theorem sourcePrimeTuple_grid_sum (s : Shell) (N D r : ℕ) (hN : 2 ≤ N) (W : ℕ → ℝ) :
    (∑ v ∈ sourceAllPrimeTuples N r,
      W (∏ i, v i) * (if shellMem s N (∏ i, v i) then sourceFullPrimeTupleLabel v else 0)) =
      ∑ t ∈ sourcePrimeLogGridTupleIndices N D (r+1), ∑ v ∈ sourcePrimeGridTuples N D r t,
        W (∏ i, v i) * (if shellMem s N (∏ i, v i) then sourceFullPrimeTupleLabel v else 0) := by
  let F := fun v : Fin (r+1) → ℕ =>
    W (∏ i, v i) * (if shellMem s N (∏ i, v i) then sourceFullPrimeTupleLabel v else 0)
  have hmap : ∀ v ∈ sourceAllPrimeTuples N r,
      sourceFullTupleGridIndex N D v ∈ sourcePrimeLogGridTupleIndices N D (r+1) := by
    intro v hv
    apply Fintype.mem_piFinset.mpr
    intro i
    exact (sourcePrimeLogGrid_prime_cover N D (v i) hN
      (sourceAllPrimeTuples_prime N r v hv i) (sourceAllPrimeTuples_le N r v hv i)).1
  change (∑ v ∈ sourceAllPrimeTuples N r, F v) = _
  rw [← Finset.sum_fiberwise_of_maps_to hmap F]
  apply Finset.sum_congr rfl
  intro t ht
  have hsub : (sourceAllPrimeTuples N r).filter (fun v => sourceFullTupleGridIndex N D v = t) ⊆
      sourcePrimeGridTuples N D r t := by
    intro v hv
    obtain ⟨hv, hidx⟩ := Finset.mem_filter.mp hv
    apply Fintype.mem_piFinset.mpr
    intro i
    rw [← hidx]
    exact (sourcePrimeLogGrid_prime_cover N D (v i) hN
      (sourceAllPrimeTuples_prime N r v hv i) (sourceAllPrimeTuples_le N r v hv i)).2
  apply Finset.sum_subset hsub
  intro v hv hnot
  have hp := sourcePrimeGridTuples_prime N D r t v hv
  have hJ : ¬ shellMem s N (∏ i, v i) := by
    intro hJ
    apply hnot
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, sourceFullTupleGridIndex_eq_of_mem N D r hN t v hv⟩
    intro i
    exact PrimeHarmonic.mem_primesUpTo.mpr
      ⟨hp i, sourcePrimeTuple_shell_factor_le_target s N (by omega) v hp hJ i⟩
  simp only [F, if_neg hJ, mul_zero]

theorem sourcePrimeTuple_grid_sum_active (s : Shell) (N D r : ℕ)
    (hN : 2 ≤ N) (hr : 1 ≤ r) (W : ℕ → ℝ) :
    (∑ t ∈ sourcePrimeLogGridTupleIndices N D (r+1), ∑ v ∈ sourcePrimeGridTuples N D r t,
      W (∏ i, v i) * (if shellMem s N (∏ i, v i) then sourceFullPrimeTupleLabel v else 0)) =
      ∑ t ∈ sourceActualPrimeLogGridBoxes s N D r, ∑ v ∈ sourcePrimeGridTuples N D r t,
        W (∏ i, v i) * (if shellMem s N (∏ i, v i) then sourceFullPrimeTupleLabel v else 0) := by
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro t ht hnot
  have hactive : ¬ sourceActualPrimeLogGridActive s N D r t := by
    intro ha
    exact hnot (Finset.mem_filter.mpr ⟨ht, ha⟩)
  apply Finset.sum_eq_zero
  intro v hv
  by_cases hJ : shellMem s N (∏ i, v i)
  · have hlabel : sourceFullPrimeTupleLabel v = 0 := by
      by_contra h
      have hactual := sourcePrimeTuple_mem_actual_of_shell_label_nonzero s N (by omega) hr v
        (sourcePrimeGridTuples_prime N D r t v hv) hJ h
      exact hactive ⟨v, hactual, sourcePrimeGridTuples_axes N D r t v hv⟩
    simp only [if_pos hJ, hlabel, mul_zero]
  · simp only [if_neg hJ, mul_zero]

theorem sourceCompositeCoefficient_sum_eq_active_grid (s : Shell) (N D : ℕ)
    (hN : 2 ≤ N) (W : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 N, W n * sourceCompositeCoefficient s N n) =
      ∑ r ∈ Finset.Icc 2 6, ∑ t ∈ sourceActualPrimeLogGridBoxes s N D r,
        ∑ v ∈ sourcePrimeGridTuples N D r t,
          W (∏ i, v i) * (if shellMem s N (∏ i, v i) then sourceFullPrimeTupleLabel v else 0) := by
  rw [sourceCompositeCoefficient_sum_eq_all_prime_tuples s N (by omega) W]
  apply Finset.sum_congr rfl
  intro r hr
  rw [sourcePrimeTuple_grid_sum s N D r hN W,
    sourcePrimeTuple_grid_sum_active s N D r hN (by have := (Finset.mem_Icc.mp hr).1; omega) W]

def sourcePrimeGridLabelFiber (N D r : ℕ) (t : Fin (r+1) → ℕ) (n : ℕ) : ℝ :=
  ∑ v ∈ (sourcePrimeGridTuples N D r t).filter (fun v => (∏ i, v i) = n),
    sourceFullPrimeTupleLabel v

def sourceActivePrimeGridCoefficient (s : Shell) (N D n : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 2 6, ∑ t ∈ sourceActualPrimeLogGridBoxes s N D r,
    sourcePrimeGridLabelFiber N D r t n

theorem sourceCompositeCoefficient_eq_active_grid (s : Shell) (N D n : ℕ)
    (hN : 2 ≤ N) :
    sourceCompositeCoefficient s N n =
      if shellMem s N n then sourceActivePrimeGridCoefficient s N D n else 0 := by
  have h := sourceCompositeCoefficient_sum_eq_active_grid s N D hN
    (fun m => if m = n then 1 else 0)
  have hleft : (∑ m ∈ Finset.Icc 1 N,
      (if m = n then (1 : ℝ) else 0)*sourceCompositeCoefficient s N m) =
      sourceCompositeCoefficient s N n := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
    split_ifs with hn
    · rfl
    · have hLoss : unprojectedCompositeLoss s N n = 0 := by
        by_contra hLoss
        have hF := unprojectedCompositeLoss_nonzero_source s N n hLoss
        have hn1 := unprojectedSource_nonzero_gt_one s N n hF
        have hJ := (unprojectedSource_support s N n hF).1
        exact hn (Finset.mem_Icc.mpr ⟨by omega, (shellMem_lt_target s (by omega) hJ).le⟩)
      simp only [sourceCompositeCoefficient, hLoss, neg_zero]
  rw [hleft] at h
  rw [h]
  unfold sourceActivePrimeGridCoefficient
  by_cases hJ : shellMem s N n
  · rw [if_pos hJ]
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro t ht
    rw [sourcePrimeGridLabelFiber, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v hv
    by_cases hn : (∏ i, v i) = n <;> simp [hn, hJ]
  · rw [if_neg hJ]
    apply Finset.sum_eq_zero
    intro r hr
    apply Finset.sum_eq_zero
    intro t ht
    apply Finset.sum_eq_zero
    intro v hv
    by_cases hn : (∏ i, v i) = n <;> simp [hn, hJ]

theorem actualSource_eq_prime_add_active_grid (s : Shell) (N D n : ℕ) (hN : 2 ≤ N) :
    actualSource s N n =
      (if n.Coprime N ∧ shellMem s N n ∧ n.Prime then Real.log n else 0) +
      (if n.Coprime N ∧ shellMem s N n then
        Real.log n * sourceActivePrimeGridCoefficient s N D n else 0) := by
  rw [sourceActualCompositeCoefficient_source_identity,
    sourceActualCompositeCoefficient, sourceCompositeCoefficient_eq_active_grid s N D n hN]
  split_ifs <;> simp_all

end GoldbachChowla
