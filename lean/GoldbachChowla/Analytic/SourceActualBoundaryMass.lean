import GoldbachChowla.Analytic.SourceActualGridLabelPartition
import GoldbachChowla.Analytic.SourceWeightBoundaryUnion

/-! Exact ordinary mass of the actual merged bad-box envelope.
The product fibers count the tuple union once. Grid uniqueness also gives
the precise sum of literal rectangle fibers needed by distribution
estimates. Target-unit deletion only decreases the positive mass. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open Filter

namespace GoldbachChowla

theorem sourceActualGridBadTupleUnion_prime (s : Shell) (N D r : ℕ)
    (v : Fin (r + 1) → ℕ) (hv : v ∈ sourceActualGridBadTupleUnion s N D r) :
    ∀ i, (v i).Prime := by
  obtain ⟨t, ht, hvt⟩ := Finset.mem_biUnion.mp hv
  exact sourcePrimeGridTuples_prime N D r t v hvt

theorem sourceActualGridBadTupleUnion_filter_eq_boundary (s : Shell) (N D r : ℕ) :
    (sourceActualGridBadTupleUnion s N D r).filter (fun v => (∏ i, v i) ≤ N) =
      sourceWeightBoundaryTuples s N D r := by
  ext v
  rw [Finset.mem_filter, mem_sourceWeightBoundaryTuples_iff]
  constructor
  · rintro ⟨hv, hprod⟩
    obtain ⟨t, ht, hvt⟩ := Finset.mem_biUnion.mp hv
    exact ⟨hprod, t, ht, Fintype.mem_piFinset.mp hvt⟩
  · rintro ⟨hprod, t, ht, haxes⟩
    exact ⟨Finset.mem_biUnion.mpr ⟨t, ht, Fintype.mem_piFinset.mpr haxes⟩, hprod⟩

theorem sourceActualGridBadTupleUnion_Icc_filter_eq_boundary (s : Shell) (N D r : ℕ) :
    (sourceActualGridBadTupleUnion s N D r).filter
        (fun v => (∏ i, v i) ∈ Finset.Icc 1 N) = sourceWeightBoundaryTuples s N D r := by
  rw [← sourceActualGridBadTupleUnion_filter_eq_boundary s N D r]
  ext v
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hv, hpos, hprod⟩
    exact ⟨hv, hprod⟩
  · rintro ⟨hv, hprod⟩
    exact ⟨hv, sourcePrimeTuple_product_pos v (sourceActualGridBadTupleUnion_prime s N D r v hv), hprod⟩

/-- Every prime tuple in the merged bad union contributes to its unique
integer-product fiber, including repeated primes and their multiplicity. -/
theorem sourceActualGridBadPositiveFiber_mass_eq_card (s : Shell) (N D r : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, sourceActualGridBadPositiveFiber s N D r n) =
      ((sourceWeightBoundaryTuples s N D r).card : ℝ) := by
  have hnat := Finset.sum_card_fiberwise_eq_card_filter
    (sourceActualGridBadTupleUnion s N D r) (Finset.Icc 1 N) (fun v => ∏ i, v i)
  rw [sourceActualGridBadTupleUnion_Icc_filter_eq_boundary] at hnat
  unfold sourceActualGridBadPositiveFiber
  exact_mod_cast hnat

/-- The literal grid intervals are disjoint, so summing positive fibers
over bad boxes agrees exactly with the fiber of the previously merged
tuple union. No box multiplicity occurs in this identity. -/
theorem sourceActualGridBadPositiveFiber_eq_sum_bad (s : Shell) (N D r n : ℕ) (hN : 2 ≤ N) :
    sourceActualGridBadPositiveFiber s N D r n =
      ∑ t ∈ sourceActualGridBadBoxes s N D r, sourcePrimeGridPositiveFiber N D r t n := by
  have hpair : (↑(sourceActualGridBadBoxes s N D r) : Set (Fin (r + 1) → ℕ)).PairwiseDisjoint
      (fun t => (sourcePrimeGridTuples N D r t).filter (fun v => (∏ i, v i) = n)) := by
    intro t ht u hu htu
    exact (sourcePrimeGridTuples_disjoint N D r hN t u htu).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  unfold sourceActualGridBadPositiveFiber sourceActualGridBadTupleUnion
  rw [Finset.filter_biUnion, Finset.card_biUnion hpair, Nat.cast_sum]
  rfl

def sourceActualBoundaryPositiveEnvelope (s : Shell) (D : ℕ) : Source :=
  fun N n => 512 * (∑ r ∈ Finset.Icc 2 6,
    if n.Coprime N then sourceActualGridBadPositiveFiber s N D r n else 0)

theorem sourceActualBoundaryPositiveEnvelope_nonneg (s : Shell) (D N n : ℕ) :
    0 ≤ sourceActualBoundaryPositiveEnvelope s D N n := by
  unfold sourceActualBoundaryPositiveEnvelope
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro r hr
  split_ifs
  · exact sourceActualGridBadPositiveFiber_nonneg s N D r n
  · exact le_rfl

theorem sourceActualBoundaryPositiveEnvelope_mass_le_card (s : Shell) (D N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, sourceActualBoundaryPositiveEnvelope s D N n) ≤
      512 * ((sourceWeightBoundaryUnion s N D).card : ℝ) := by
  unfold sourceActualBoundaryPositiveEnvelope
  rw [← Finset.mul_sum, Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∑ r ∈ Finset.Icc 2 6, ∑ n ∈ Finset.Icc 1 N,
        sourceActualGridBadPositiveFiber s N D r n := by
      apply Finset.sum_le_sum
      intro r hr
      apply Finset.sum_le_sum
      intro n hn
      split_ifs
      · exact le_rfl
      · exact sourceActualGridBadPositiveFiber_nonneg s N D r n
    _ = ∑ r ∈ Finset.Icc 2 6, ((sourceWeightBoundaryTuples s N D r).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro r hr
      exact sourceActualGridBadPositiveFiber_mass_eq_card s N D r
    _ = ((sourceWeightBoundaryUnion s N D).card : ℝ) := by
      simp only [sourceWeightBoundaryUnion, Finset.card_sigma, Nat.cast_sum]

/-- The positive union envelope has arbitrary ordinary logarithmic mass
precision, with the actual finite face constant and no mass or BV input. -/
theorem sourceActualBoundaryPositiveEnvelope_mass_log_precision
    (s : Shell) (p D : ℕ) (hD : p + 1 ≤ D) :
    ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ Finset.Icc 1 N, sourceActualBoundaryPositiveEnvelope s D N n) ≤
        512 * sourceWeightBoundaryUnionConstant * N / (Real.log N)^p := by
  filter_upwards [sourceWeightBoundaryUnion_precision s p D hD] with N hcount
  calc
    _ ≤ 512 * ((sourceWeightBoundaryUnion s N D).card : ℝ) :=
      sourceActualBoundaryPositiveEnvelope_mass_le_card s D N
    _ ≤ 512 * (sourceWeightBoundaryUnionConstant * N / (Real.log N)^p) :=
      mul_le_mul_of_nonneg_left hcount (by norm_num)
    _ = _ := by ring

end GoldbachChowla
