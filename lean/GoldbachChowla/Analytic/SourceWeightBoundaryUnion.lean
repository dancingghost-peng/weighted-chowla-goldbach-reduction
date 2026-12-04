import GoldbachChowla.Analytic.SourceWeightLabelGrid
import GoldbachChowla.Analytic.SourceActivePrimeGridLower

/-! Ordinary counts for the full union of actual bad prime grid boxes.
All actual label faces and all physical dimensions 3 through 7 are merged
before counting. Only the fixed finite face families enter the constant;
the number of moving boxes never multiplies the boundary error. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open Filter

namespace GoldbachChowla

def sourceWeightBoundaryOtherCutoff (N : ℕ) : ℕ := Nat.floor ((N : ℝ)^(31/32 : ℝ))

def sourceWeightBoundaryOtherCandidates (N r : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 N)).filter
    (fun x => (∀ i, (x i).Prime) ∧ (∏ i, x i) ≤ sourceWeightBoundaryOtherCutoff N)

def sourceWeightBoundaryGridBox (N D : ℕ) {r : ℕ}
    (t : Fin (r + 1) → ℕ) : SourceLogBox (r + 1) :=
  sourcePrimeLogGridLogBox (sourcePrimeLogGridStep N D) t

def sourceWeightBoundaryPoint (s : Shell) (N D r : ℕ) (w : Fin (r + 1) → ℕ) : Prop :=
  (∏ i, w i) ≤ N ∧ ∃ t ∈ sourceWeightLabelBadBoxes
      (sourceActualPrimeLogGridBoxes s N D r) (sourceWeightBoundaryGridBox N D),
    ∀ i, w i ∈ sourcePrimeLogGridPrimeAxis N D (t i)

def sourceWeightBoundaryTuples (s : Shell) (N D r : ℕ) : Finset (Fin (r + 1) → ℕ) :=
  (Fintype.piFinset (fun _ : Fin (r + 1) => Finset.Icc 1 N)).filter
    (sourceWeightBoundaryPoint s N D r)

theorem sourceWeightBoundaryPoint_prime (s : Shell) (N D r : ℕ)
    (w : Fin (r + 1) → ℕ) (hw : sourceWeightBoundaryPoint s N D r w) :
    ∀ i, (w i).Prime := by
  obtain ⟨_, t, ht, haxes⟩ := hw
  exact fun i => (Finset.mem_filter.mp (haxes i)).2

theorem sourceWeightBoundaryPoint_mem_carrier (s : Shell) (N D r : ℕ)
    (w : Fin (r + 1) → ℕ) (hw : sourceWeightBoundaryPoint s N D r w) :
    w ∈ Fintype.piFinset (fun _ : Fin (r + 1) => Finset.Icc 1 N) := by
  have hp := sourceWeightBoundaryPoint_prime s N D r w hw
  apply Fintype.mem_piFinset.mpr
  intro i
  have hdiv : w i ∣ ∏ j, w j := Finset.dvd_prod_of_mem (fun j => w j) (Finset.mem_univ i)
  have hle : w i ≤ ∏ j, w j := Nat.le_of_dvd (sourcePrimeTuple_product_pos w hp) hdiv
  exact Finset.mem_Icc.mpr ⟨(hp i).pos, hle.trans hw.1⟩

theorem mem_sourceWeightBoundaryTuples_iff (s : Shell) (N D r : ℕ)
    (w : Fin (r + 1) → ℕ) :
    w ∈ sourceWeightBoundaryTuples s N D r ↔ sourceWeightBoundaryPoint s N D r w := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨sourceWeightBoundaryPoint_mem_carrier s N D r w h, h⟩

theorem sourceWeightBoundaryPoint_badBoxPoint (s : Shell) (N D r : ℕ)
    (w : Fin (r + 1) → ℕ) (hw : sourceWeightBoundaryPoint s N D r w) :
    sourceWeightLabelBadBoxPoint (sourceActualPrimeLogGridBoxes s N D r)
      (sourceWeightBoundaryGridBox N D) w := by
  obtain ⟨_, t, ht, haxes⟩ := hw
  refine ⟨fun i => (Finset.mem_filter.mp (haxes i)).2, t, ht, ?_⟩
  exact sourcePrimeLogGridLogBox_contains _ t w (fun i => (Finset.mem_filter.mp (haxes i)).1)

theorem sourceWeightBoundaryPoint_other_mem (s : Shell) (N D r : ℕ)
    (hother : ∀ t : Fin (r + 1) → ℕ, sourceActualPrimeLogGridActive s N D r t →
      ∀ w : Fin (r + 1) → ℕ, (∀ i, w i ∈ sourcePrimeLogGridPrimeAxis N D (t i)) →
      (∏ i, w i) ≤ N → ∀ j, (∏ i, sourceAffineFaceOthers j w i) ≤ sourceWeightBoundaryOtherCutoff N)
    (w : Fin (r + 1) → ℕ) (hw : sourceWeightBoundaryPoint s N D r w) (j : Fin (r + 1)) :
    sourceAffineFaceOthers j w ∈ sourceWeightBoundaryOtherCandidates N r := by
  have hcarrier := sourceWeightBoundaryPoint_mem_carrier s N D r w hw
  have hp := sourceWeightBoundaryPoint_prime s N D r w hw
  obtain ⟨hprod, t, ht, haxes⟩ := hw
  have htactive : sourceActualPrimeLogGridActive s N D r t :=
    (Finset.mem_filter.mp ((mem_sourceWeightLabelBadBoxes_iff _ _ t).mp ht).1).2
  apply Finset.mem_filter.mpr
  constructor
  · apply Fintype.mem_piFinset.mpr
    intro i
    exact Fintype.mem_piFinset.mp hcarrier (sourceAffinePivotSwap j i.castSucc)
  · exact ⟨sourceAffineFaceOthers_prime j w hp, hother t htactive w haxes hprod j⟩

def sourceWeightBoundaryFaceEnvelope (s : Shell) (N D r : ℕ)
    (f : (Fin r → ℝ) →ᵃ[ℝ] ℝ) : Finset (Fin (r + 1) → ℕ) :=
  sourceAffineFaceCrossingFullTuples (sourceActualPrimeLogGridBoxes s N D r)
    (sourceWeightBoundaryGridBox N D) (sourceWeightFaceLiftCoefficients f)
    (sourceWeightLabelFacePivot f) N (sourceWeightBoundaryOtherCandidates N r)
    (fun _ => Finset.Icc 1 N)

theorem sourceWeightBoundaryTuples_subset_faces (s : Shell) (N D r : ℕ)
    (hother : ∀ t : Fin (r + 1) → ℕ, sourceActualPrimeLogGridActive s N D r t →
      ∀ w : Fin (r + 1) → ℕ, (∀ i, w i ∈ sourcePrimeLogGridPrimeAxis N D (t i)) →
      (∏ i, w i) ≤ N → ∀ j, (∏ i, sourceAffineFaceOthers j w i) ≤ sourceWeightBoundaryOtherCutoff N) :
    sourceWeightBoundaryTuples s N D r ⊆
      (sourceWeightLabelFaces r).biUnion (sourceWeightBoundaryFaceEnvelope s N D r) := by
  intro w hw
  have hpoint := (mem_sourceWeightBoundaryTuples_iff s N D r w).mp hw
  have hbad := sourceWeightBoundaryPoint_badBoxPoint s N D r w hpoint
  obtain ⟨f, hf, hcross⟩ := (sourceWeightLabelBadBoxPoint_iff_faceUnion _ _ w).mp hbad
  apply Finset.mem_biUnion.mpr
  refine ⟨f, hf, ?_⟩
  apply sourceAffineFace_mem_full_of_point
  · exact hcross
  · exact hpoint.1
  · exact sourceWeightBoundaryPoint_other_mem s N D r hother w hpoint _
  · have hcarrier := sourceWeightBoundaryPoint_mem_carrier s N D r w hpoint
    exact Fintype.mem_piFinset.mp hcarrier _

theorem sourceWeightBoundaryTuples_card_le_faces (s : Shell) (N D r : ℕ)
    (hother : ∀ t : Fin (r + 1) → ℕ, sourceActualPrimeLogGridActive s N D r t →
      ∀ w : Fin (r + 1) → ℕ, (∀ i, w i ∈ sourcePrimeLogGridPrimeAxis N D (t i)) →
      (∏ i, w i) ≤ N → ∀ j, (∏ i, sourceAffineFaceOthers j w i) ≤ sourceWeightBoundaryOtherCutoff N) :
    ((sourceWeightBoundaryTuples s N D r).card : ℝ) ≤
      ∑ f ∈ sourceWeightLabelFaces r, ((sourceWeightBoundaryFaceEnvelope s N D r f).card : ℝ) := by
  have hcover := Finset.card_le_card (sourceWeightBoundaryTuples_subset_faces s N D r hother)
  have hcount := Finset.card_biUnion_le
    (s := sourceWeightLabelFaces r) (t := sourceWeightBoundaryFaceEnvelope s N D r)
  have htotal := hcover.trans hcount
  exact_mod_cast htotal

theorem sourceWeightBoundaryOtherCandidates_prime (N r : ℕ)
    (x : Fin r → ℕ) (hx : x ∈ sourceWeightBoundaryOtherCandidates N r) :
    ∀ i, (x i).Prime := (Finset.mem_filter.mp hx).2.1

theorem sourceWeightBoundaryOtherCandidates_product_le (N r : ℕ)
    (x : Fin r → ℕ) (hx : x ∈ sourceWeightBoundaryOtherCandidates N r) :
    (∏ i, x i) ≤ sourceWeightBoundaryOtherCutoff N := (Finset.mem_filter.mp hx).2.2

def sourceWeightBoundaryFaceConstant {r : ℕ} (f : (Fin r → ℝ) →ᵃ[ℝ] ℝ) : ℝ :=
  2 * sourceAffineFaceEnvelopeConstant (sourceWeightFaceLiftCoefficients f) (sourceWeightLabelFacePivot f)

def sourceWeightBoundaryDimensionConstant (r : ℕ) : ℝ :=
  ∑ f ∈ sourceWeightLabelFaces r, sourceWeightBoundaryFaceConstant f

def sourceWeightBoundaryUnionConstant : ℝ :=
  1 + ∑ r ∈ Finset.Icc 2 6, sourceWeightBoundaryDimensionConstant r

theorem sourceWeightBoundaryFaceConstant_pos {r : ℕ} (f : (Fin r → ℝ) →ᵃ[ℝ] ℝ) :
    0 < sourceWeightBoundaryFaceConstant f :=
  mul_pos (by norm_num) (sourceAffineFaceEnvelopeConstant_pos _ _)

theorem sourceWeightBoundaryDimensionConstant_nonneg (r : ℕ) :
    0 ≤ sourceWeightBoundaryDimensionConstant r :=
  Finset.sum_nonneg (fun f _ => (sourceWeightBoundaryFaceConstant_pos f).le)

theorem sourceWeightBoundaryUnionConstant_pos : 0 < sourceWeightBoundaryUnionConstant := by
  unfold sourceWeightBoundaryUnionConstant
  have h := Finset.sum_nonneg (fun r (_ : r ∈ Finset.Icc 2 6) =>
    sourceWeightBoundaryDimensionConstant_nonneg r)
  linarith

theorem sourceWeightBoundaryFaceEnvelope_precision (s : Shell) (r p D : ℕ)
    (hD : p + 1 ≤ D) (f : (Fin r → ℝ) →ᵃ[ℝ] ℝ) (hf : f ∈ sourceWeightLabelFaces r) :
    ∀ᶠ N : ℕ in atTop,
      ((sourceWeightBoundaryFaceEnvelope s N D r f).card : ℝ) ≤
        sourceWeightBoundaryFaceConstant f * N / (Real.log N)^p := by
  have hgeneric := sourceAffineFace_crossing_full_tuples_log_precision
    (ι := Fin (r + 1) → ℕ) (sourceWeightFaceLiftCoefficients f) (sourceWeightLabelFacePivot f)
    (sourceWeightLabelFacePivot_ne_zero r f hf) (1/32) (by norm_num) p D hD
  filter_upwards [hgeneric] with N hN
  have hM : (sourceWeightBoundaryOtherCutoff N : ℝ) ≤ (N : ℝ)^(1-(1/32 : ℝ)) := by
    norm_num only [show (1 - (1/32 : ℝ)) = 31/32 by norm_num]
    exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have h := hN (sourceActualPrimeLogGridBoxes s N D r) (sourceWeightBoundaryGridBox N D)
    (sourceWeightBoundaryOtherCandidates N r) (fun _ => Finset.Icc 1 N)
    (sourceWeightBoundaryOtherCutoff N)
    (by
      intro t ht
      exact sourcePrimeLogGridLogBox_width _ t)
    (sourceWeightBoundaryOtherCandidates_prime N r)
    (sourceWeightBoundaryOtherCandidates_product_le N r) hM
  simpa only [sourceWeightBoundaryFaceEnvelope, sourceWeightBoundaryGridBox,
    sourcePrimeLogGridStep, sourceWeightBoundaryFaceConstant] using h

theorem sourceWeightBoundaryTuples_precision (s : Shell) (r p D : ℕ) (hD : p + 1 ≤ D) :
    ∀ᶠ N : ℕ in atTop,
      ((sourceWeightBoundaryTuples s N D r).card : ℝ) ≤
        sourceWeightBoundaryDimensionConstant r * N / (Real.log N)^p := by
  have hfaces : ∀ᶠ N : ℕ in atTop, ∀ f ∈ sourceWeightLabelFaces r,
      ((sourceWeightBoundaryFaceEnvelope s N D r f).card : ℝ) ≤
        sourceWeightBoundaryFaceConstant f * N / (Real.log N)^p :=
    (eventually_all_finset (sourceWeightLabelFaces r)).mpr
      (fun f hf => sourceWeightBoundaryFaceEnvelope_precision s r p D hD f hf)
  filter_upwards [hfaces, sourceActualPrimeLogGrid_candidate_other_product_floor_eventually s D]
    with N hfaces hother
  have hcount := sourceWeightBoundaryTuples_card_le_faces s N D r (hother r)
  refine hcount.trans ?_
  calc
    _ ≤ ∑ f ∈ sourceWeightLabelFaces r,
        sourceWeightBoundaryFaceConstant f * N / (Real.log N)^p := Finset.sum_le_sum hfaces
    _ = sourceWeightBoundaryDimensionConstant r * N / (Real.log N)^p := by
      rw [sourceWeightBoundaryDimensionConstant, ← Finset.sum_div, ← Finset.sum_mul]

def sourceWeightBoundaryUnion (s : Shell) (N D : ℕ) :=
  (Finset.Icc 2 6).sigma (sourceWeightBoundaryTuples s N D)

/-- All actual source dimensions and all actual label faces. The constant
is fixed by the weight labels; it is independent of N, D and the number of
active moving prime boxes. This remains an ordinary geometric count. -/
theorem sourceWeightBoundaryUnion_precision (s : Shell) (p D : ℕ) (hD : p + 1 ≤ D) :
    ∀ᶠ N : ℕ in atTop,
      ((sourceWeightBoundaryUnion s N D).card : ℝ) ≤
        sourceWeightBoundaryUnionConstant * N / (Real.log N)^p := by
  have hdimensions : ∀ᶠ N : ℕ in atTop, ∀ r ∈ Finset.Icc 2 6,
      ((sourceWeightBoundaryTuples s N D r).card : ℝ) ≤
        sourceWeightBoundaryDimensionConstant r * N / (Real.log N)^p :=
    (eventually_all_finset (Finset.Icc 2 6)).mpr
      (fun r _ => sourceWeightBoundaryTuples_precision s r p D hD)
  filter_upwards [hdimensions] with N hN
  have hbase : 0 ≤ (N : ℝ) / (Real.log N)^p := by positivity
  have hcount : ((sourceWeightBoundaryUnion s N D).card : ℝ) ≤
      (∑ r ∈ Finset.Icc 2 6, sourceWeightBoundaryDimensionConstant r) * N / (Real.log N)^p := by
    unfold sourceWeightBoundaryUnion
    rw [Finset.card_sigma, Nat.cast_sum]
    calc
      _ ≤ ∑ r ∈ Finset.Icc 2 6,
          sourceWeightBoundaryDimensionConstant r * N / (Real.log N)^p := Finset.sum_le_sum hN
      _ = _ := by rw [← Finset.sum_div, ← Finset.sum_mul]
  refine hcount.trans ?_
  unfold sourceWeightBoundaryUnionConstant
  have hcoef : (∑ r ∈ Finset.Icc 2 6, sourceWeightBoundaryDimensionConstant r) ≤
      1 + ∑ r ∈ Finset.Icc 2 6, sourceWeightBoundaryDimensionConstant r := by linarith
  have hpaid := mul_le_mul_of_nonneg_right hcoef hbase
  simpa only [mul_div_assoc] using hpaid

end GoldbachChowla
