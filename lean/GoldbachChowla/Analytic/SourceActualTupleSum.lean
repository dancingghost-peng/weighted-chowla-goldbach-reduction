import GoldbachChowla.Analytic.UnprojectedSourceFactors
import GoldbachChowla.Analytic.SourcePrimeTupleReconstruction
import GoldbachChowla.Analytic.SourcePrimeCellCoordinates
import Mathlib.Tactic

/-! Literal reconstruction of the actual unprojected composite loss.
The finite carrier consists of the canonical strictly sorted prime tuple
of each nonzero loss integer. Shell and coagulation conditions are
retained, and the finite weighted loss sum is an exact identity. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

def sourceCanonicalPrimeSigmaTuple (n : ℕ) : Σ k : ℕ, Fin k → ℕ :=
  ⟨n.primeFactorsList.length, sourceCanonicalPrimeTuple n⟩

theorem sourceCanonicalPrimeSigmaTuple_product (n : ℕ) (hn : n ≠ 0) :
    sourcePrimeSigmaProduct (sourceCanonicalPrimeSigmaTuple n) = n :=
  sourceCanonicalPrimeTuple_product n hn

def unprojectedCompositeIntegerCarrier (s : Shell) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => unprojectedCompositeLoss s N n ≠ 0)

def unprojectedCompositePrimeTuples (s : Shell) (N : ℕ) :
    Finset (Σ k : ℕ, Fin k → ℕ) :=
  (unprojectedCompositeIntegerCarrier s N).image sourceCanonicalPrimeSigmaTuple

theorem unprojectedCompositePrimeTuples_prime (s : Shell) (N : ℕ)
    (t : Σ k : ℕ, Fin k → ℕ) (ht : t ∈ unprojectedCompositePrimeTuples s N) :
    ∀ i, (t.2 i).Prime := by
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ht
  exact sourceCanonicalPrimeTuple_prime n

theorem unprojectedCompositePrimeTuples_strictMono (s : Shell) (N : ℕ)
    (t : Σ k : ℕ, Fin k → ℕ) (ht : t ∈ unprojectedCompositePrimeTuples s N) :
    StrictMono t.2 := by
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ht
  have hL := (Finset.mem_filter.mp hn).2
  exact sourceCanonicalPrimeTuple_strictMono n
    (unprojectedSource_nonzero_squarefree s N n (unprojectedCompositeLoss_nonzero_source s N n hL))

theorem unprojectedCompositePrimeTuples_length_range (s : Shell) (N : ℕ)
    (t : Σ k : ℕ, Fin k → ℕ) (ht : t ∈ unprojectedCompositePrimeTuples s N) :
    3 ≤ t.1 ∧ t.1 ≤ 7 := by
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ht
  exact unprojectedCompositeLoss_factor_count_range s N n (Finset.mem_filter.mp hn).2

theorem unprojectedCompositePrimeTuples_product_mem (s : Shell) (N : ℕ)
    (t : Σ k : ℕ, Fin k → ℕ) (ht : t ∈ unprojectedCompositePrimeTuples s N) :
    sourcePrimeSigmaProduct t ∈ unprojectedCompositeIntegerCarrier s N := by
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ht
  have hnpos : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  simpa only [sourceCanonicalPrimeSigmaTuple_product n hnpos.ne'] using hn

theorem unprojectedCompositePrimeTuples_image_product (s : Shell) (N : ℕ) :
    (unprojectedCompositePrimeTuples s N).image sourcePrimeSigmaProduct =
      unprojectedCompositeIntegerCarrier s N := by
  ext n
  constructor
  · intro hn
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hn
    exact unprojectedCompositePrimeTuples_product_mem s N t ht
  · intro hn
    have hnpos : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    refine Finset.mem_image.mpr ⟨sourceCanonicalPrimeSigmaTuple n, ?_,
      sourceCanonicalPrimeSigmaTuple_product n hnpos.ne'⟩
    exact Finset.mem_image.mpr ⟨n, hn, rfl⟩

theorem unprojectedCompositePrimeTuples_reconstruct (s : Shell) (N : ℕ)
    (t : Σ k : ℕ, Fin k → ℕ) (ht : t ∈ unprojectedCompositePrimeTuples s N) :
    List.ofFn t.2 = (sourcePrimeSigmaProduct t).primeFactorsList :=
  sourceStrictPrimeTuple_ofFn_eq_primeFactorsList t.2
    (unprojectedCompositePrimeTuples_prime s N t ht)
    (unprojectedCompositePrimeTuples_strictMono s N t ht) rfl

theorem unprojectedCompositePrimeTuples_logVector (s : Shell) (N : ℕ)
    (t : Σ k : ℕ, Fin k → ℕ) (ht : t ∈ unprojectedCompositePrimeTuples s N) :
    logVector (sourcePrimeSigmaProduct t) (sourcePrimeSigmaProduct t) =
      List.ofFn (fun i => Real.log (t.2 i) / Real.log (sourcePrimeSigmaProduct t)) := by
  unfold logVector
  rw [← unprojectedCompositePrimeTuples_reconstruct s N t ht, List.map_ofFn]
  simp only [Function.comp_def]

theorem unprojectedCompositePrimeTuples_weightH (s : Shell) (N : ℕ)
    (t : Σ k : ℕ, Fin k → ℕ) (ht : t ∈ unprojectedCompositePrimeTuples s N) :
    WeightH (logVector (sourcePrimeSigmaProduct t) (sourcePrimeSigmaProduct t)) := by
  have hL := (Finset.mem_filter.mp (unprojectedCompositePrimeTuples_product_mem s N t ht)).2
  have hs := unprojectedCompositeLoss_nonzero_support s N (sourcePrimeSigmaProduct t) hL
  exact unprojectedFactorSupport_composite_weightH s N _ hs.1 hs.2

theorem unprojectedCompositePrimeTuples_coordinates_gt_eighth (s : Shell) (N : ℕ)
    (t : Σ k : ℕ, Fin k → ℕ) (ht : t ∈ unprojectedCompositePrimeTuples s N) :
    ∀ i, (1 / 8 : ℝ) < Real.log (t.2 i) / Real.log (sourcePrimeSigmaProduct t) := by
  have hL := (Finset.mem_filter.mp (unprojectedCompositePrimeTuples_product_mem s N t ht)).2
  intro i
  apply unprojectedCompositeLoss_coordinates_gt_eighth s N (sourcePrimeSigmaProduct t) hL
  rw [unprojectedCompositePrimeTuples_logVector s N t ht]
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

theorem unprojectedCompositePrimeTuples_factor_le_target (s : Shell) (N : ℕ)
    (t : Σ k : ℕ, Fin k → ℕ) (ht : t ∈ unprojectedCompositePrimeTuples s N) :
    ∀ i, t.2 i ≤ N := by
  have hnrange := Finset.mem_Icc.mp
    (Finset.mem_filter.mp (unprojectedCompositePrimeTuples_product_mem s N t ht)).1
  intro i
  have hmem : t.2 i ∈ (sourcePrimeSigmaProduct t).primeFactorsList := by
    rw [← unprojectedCompositePrimeTuples_reconstruct s N t ht]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  exact (Nat.le_of_dvd hnrange.1 (Nat.dvd_of_mem_primeFactorsList hmem)).trans hnrange.2

theorem unprojectedCompositeLoss_sum_eq_primeTuples (s : Shell) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, Real.log n * unprojectedCompositeLoss s N n) =
      ∑ t ∈ unprojectedCompositePrimeTuples s N,
        Real.log (sourcePrimeSigmaProduct t) *
          unprojectedCompositeLoss s N (sourcePrimeSigmaProduct t) := by
  have hfilter :
      (∑ n ∈ Finset.Icc 1 N, Real.log n * unprojectedCompositeLoss s N n) =
        ∑ n ∈ unprojectedCompositeIntegerCarrier s N,
          Real.log n * unprojectedCompositeLoss s N n := by
    symm
    rw [unprojectedCompositeIntegerCarrier, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hL : unprojectedCompositeLoss s N n = 0 <;> simp [hL]
  calc
    _ = ∑ n ∈ unprojectedCompositeIntegerCarrier s N,
        Real.log n * unprojectedCompositeLoss s N n := hfilter
    _ = ∑ n ∈ (unprojectedCompositePrimeTuples s N).image sourcePrimeSigmaProduct,
        Real.log n * unprojectedCompositeLoss s N n := by
      rw [unprojectedCompositePrimeTuples_image_product]
    _ = _ := sourceStrictPrimeSigmaTuples_sum_image _
      (unprojectedCompositePrimeTuples_prime s N)
      (unprojectedCompositePrimeTuples_strictMono s N) _

theorem unprojectedSource_sum_eq_prime_sub_primeTuples (s : Shell) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, unprojectedSource s N n) =
      (∑ n ∈ Finset.Icc 1 N, if shellMem s N n ∧ n.Prime then Real.log n else 0) -
        ∑ t ∈ unprojectedCompositePrimeTuples s N,
          Real.log (sourcePrimeSigmaProduct t) *
            unprojectedCompositeLoss s N (sourcePrimeSigmaProduct t) := by
  rw [unprojectedSource_sum_eq_prime_sub_loss, unprojectedCompositeLoss_sum_eq_primeTuples]

theorem unprojectedCompositeLoss_sum_le_tuple_cover (s : Shell) (N : ℕ)
    (T : Finset (Σ k : ℕ, Fin k → ℕ))
    (hcover : unprojectedCompositePrimeTuples s N ⊆ T) :
    (∑ n ∈ Finset.Icc 1 N, Real.log n * unprojectedCompositeLoss s N n) ≤
      ∑ t ∈ T, Real.log (sourcePrimeSigmaProduct t) *
        unprojectedCompositeLoss s N (sourcePrimeSigmaProduct t) := by
  rw [unprojectedCompositeLoss_sum_eq_primeTuples]
  exact Finset.sum_le_sum_of_subset_of_nonneg hcover (fun t _ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (unprojectedCompositeLoss_nonneg s N _))

theorem sourcePrimeTuple_split_product {r : ℕ} (v : Fin (r + 1) → ℕ) :
    sourcePrimeTupleProduct (fun i : Fin r => v i.castSucc) (v (Fin.last r)) = ∏ i, v i :=
  (Fin.prod_univ_castSucc v).symm

theorem sourceStrictPrimeTuple_projection_eq_logVector {r : ℕ}
    (v : Fin (r + 1) → ℕ) (hprime : ∀ i, (v i).Prime) (hstrict : StrictMono v) :
    projectionVector r (sourcePrimeTupleCoordinates (fun i : Fin r => v i.castSucc)
      (v (Fin.last r))) = logVector (∏ i, v i) ((∏ i, v i : ℕ) : ℝ) := by
  have hlist := sourceStrictPrimeTuple_ofFn_eq_primeFactorsList v hprime hstrict rfl
  have hcoords : sourcePrimeTupleCoordinates (fun i : Fin r => v i.castSucc)
      (v (Fin.last r)) =
        fun i : Fin r => Real.log (v i.castSucc) / Real.log ((∏ i, v i : ℕ) : ℝ) := by
    funext i
    unfold sourcePrimeTupleCoordinates
    rw [sourcePrimeTuple_split_product]
  rw [sourcePrimeTuple_projectionVector _ _ (fun i => hprime i.castSucc) (hprime (Fin.last r))]
  rw [hcoords, sourcePrimeTuple_split_product]
  unfold logVector
  rw [← hlist, List.ofFn_succ_last]
  simp only [List.map_append, List.map_singleton, List.map_ofFn, Function.comp_def]

theorem sourceStrictPrimeTuple_logVector_pairwise {k n : ℕ}
    (v : Fin k → ℕ) (hprime : ∀ i, (v i).Prime) (hstrict : StrictMono v)
    (hprod : (∏ i, v i) = n) (hn : 1 < n) : (logVector n n).Pairwise (· ≤ ·) := by
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hmono : Monotone (fun i => Real.log (v i) / Real.log (n : ℝ)) := by
    intro i j hij
    apply div_le_div_of_nonneg_right _ hlog.le
    exact Real.log_le_log (by exact_mod_cast (hprime i).pos)
      (by exact_mod_cast hstrict.monotone hij)
  have hlist := sourceStrictPrimeTuple_ofFn_eq_primeFactorsList v hprime hstrict hprod
  unfold logVector
  rw [← hlist, List.map_ofFn]
  simpa only [Function.comp_def] using hmono.sortedLE_ofFn.pairwise

theorem sourceStrictPrimeTuple_logVector_pairwise_lt {k n : ℕ}
    (v : Fin k → ℕ) (hprime : ∀ i, (v i).Prime) (hstrict : StrictMono v)
    (hprod : (∏ i, v i) = n) (hn : 1 < n) : (logVector n n).Pairwise (· < ·) := by
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hmono : StrictMono (fun i => Real.log (v i) / Real.log (n : ℝ)) := by
    intro i j hij
    exact div_lt_div_of_pos_right
      (Real.log_lt_log (by exact_mod_cast (hprime i).pos) (by exact_mod_cast hstrict hij)) hlog
  have hlist := sourceStrictPrimeTuple_ofFn_eq_primeFactorsList v hprime hstrict hprod
  unfold logVector
  rw [← hlist, List.map_ofFn]
  simpa only [Function.comp_def] using hmono.sortedLT_ofFn.pairwise

theorem unprojectedCompositePrimeTuple_domain {r : ℕ} (s : Shell) (N : ℕ)
    (v : Fin (r + 1) → ℕ)
    (hv : (⟨r + 1, v⟩ : Σ k : ℕ, Fin k → ℕ) ∈ unprojectedCompositePrimeTuples s N) :
    actualDensityDomain r (sourcePrimeTupleCoordinates (fun i : Fin r => v i.castSucc)
      (v (Fin.last r))) := by
  have hp : ∀ i : Fin (r + 1), (v i).Prime :=
    unprojectedCompositePrimeTuples_prime s N ⟨r + 1, v⟩ hv
  have hs : StrictMono v :=
    unprojectedCompositePrimeTuples_strictMono s N ⟨r + 1, v⟩ hv
  have hL : unprojectedCompositeLoss s N (∏ i, v i) ≠ 0 :=
    (Finset.mem_filter.mp
      (unprojectedCompositePrimeTuples_product_mem s N ⟨r + 1, v⟩ hv)).2
  have hn : 1 < ∏ i, v i := unprojectedSource_nonzero_gt_one s N (∏ i, v i)
    (unprojectedCompositeLoss_nonzero_source s N (∏ i, v i) hL)
  unfold actualDensityDomain
  rw [sourceStrictPrimeTuple_projection_eq_logVector v hp hs]
  constructor
  · exact unprojectedCompositePrimeTuples_weightH s N ⟨r + 1, v⟩ hv
  · exact sourceStrictPrimeTuple_logVector_pairwise (n := ∏ i, v i) v hp hs rfl hn

theorem unprojectedCompositePrimeTuple_projection_strict {r : ℕ} (s : Shell) (N : ℕ)
    (v : Fin (r + 1) → ℕ)
    (hv : (⟨r + 1, v⟩ : Σ k : ℕ, Fin k → ℕ) ∈ unprojectedCompositePrimeTuples s N) :
    (projectionVector r (sourcePrimeTupleCoordinates (fun i : Fin r => v i.castSucc)
      (v (Fin.last r)))).Pairwise (· < ·) := by
  have hp := unprojectedCompositePrimeTuples_prime s N _ hv
  have hs := unprojectedCompositePrimeTuples_strictMono s N _ hv
  have hL := (Finset.mem_filter.mp (unprojectedCompositePrimeTuples_product_mem s N _ hv)).2
  have hn := unprojectedSource_nonzero_gt_one s N _
    (unprojectedCompositeLoss_nonzero_source s N _ hL)
  rw [sourceStrictPrimeTuple_projection_eq_logVector v hp hs]
  exact sourceStrictPrimeTuple_logVector_pairwise_lt v hp hs rfl hn

theorem unprojectedCompositePrimeTuple_projection_gt_eighth {r : ℕ} (s : Shell) (N : ℕ)
    (v : Fin (r + 1) → ℕ)
    (hv : (⟨r + 1, v⟩ : Σ k : ℕ, Fin k → ℕ) ∈ unprojectedCompositePrimeTuples s N) :
    ∀ z ∈ projectionVector r (sourcePrimeTupleCoordinates (fun i : Fin r => v i.castSucc)
      (v (Fin.last r))), (1 / 8 : ℝ) < z := by
  have hp := unprojectedCompositePrimeTuples_prime s N _ hv
  have hs := unprojectedCompositePrimeTuples_strictMono s N _ hv
  have hL := (Finset.mem_filter.mp (unprojectedCompositePrimeTuples_product_mem s N _ hv)).2
  rw [sourceStrictPrimeTuple_projection_eq_logVector v hp hs]
  exact unprojectedCompositeLoss_coordinates_gt_eighth s N _ hL

theorem unprojectedCompositePrimeTuple_loss_eq {r : ℕ} (s : Shell) (N : ℕ)
    (v : Fin (r + 1) → ℕ)
    (hv : (⟨r + 1, v⟩ : Σ k : ℕ, Fin k → ℕ) ∈ unprojectedCompositePrimeTuples s N) :
    Real.log ((∏ i, v i : ℕ) : ℝ) * unprojectedCompositeLoss s N (∏ i, v i) =
      sourcePrimeTupleLoss (fun i : Fin r => v i.castSucc) (v (Fin.last r)) := by
  have hp := unprojectedCompositePrimeTuples_prime s N _ hv
  have hs := unprojectedCompositePrimeTuples_strictMono s N _ hv
  have hL := (Finset.mem_filter.mp (unprojectedCompositePrimeTuples_product_mem s N _ hv)).2
  have hsupport := unprojectedCompositeLoss_nonzero_support s N _ hL
  change unprojectedSourceFactorSupport s N (∏ i, v i) ∧ ¬ (∏ i, v i).Prime at hsupport
  rw [sourcePrimeTupleLoss_eq_charge _ _ (fun i => hp i.castSucc) (hp (Fin.last r))
    (unprojectedCompositePrimeTuple_domain s N v hv)]
  rw [sourceStrictPrimeTuple_projection_eq_logVector v hp hs, sourcePrimeTuple_split_product]
  rw [unprojectedCompositeLoss_of_support s N _ hsupport]

theorem unprojectedCompositePrimeTuples_split (s : Shell) (N : ℕ)
    (t : Σ k : ℕ, Fin k → ℕ) (ht : t ∈ unprojectedCompositePrimeTuples s N) :
    ∃ r ∈ Finset.Icc 2 6, ∃ x : Fin r → ℕ, ∃ q : ℕ,
      t = ⟨r + 1, Fin.snoc x q⟩ := by
  have hlen := unprojectedCompositePrimeTuples_length_range s N t ht
  rcases t with ⟨k, v⟩
  change 3 ≤ k ∧ k ≤ 7 at hlen
  cases k with
  | zero => omega
  | succ r =>
    refine ⟨r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.init v, v (Fin.last r), ?_⟩
    rw [Fin.snoc_init_self]

end GoldbachChowla
