import GoldbachChowla.Analytic.DensityDomainFiniteAffine
import GoldbachChowla.Analytic.SourceActualTupleSum
import Mathlib.Tactic

/-! The signed composite source label, with its exact coagulation, roughness,
and strict-order masks.  A finite collection of proper affine faces controls
the label pointwise, including all threshold and repeated-coordinate points.
Shell membership, the logarithmic weight, and the target-unit mask are kept
separate from this finite-valued label. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

def sourceCompositeWeightLabel (r : ℕ) (x : Fin r → ℝ) : ℝ :=
  if WeightH (projectionVector r x) ∧ (projectionVector r x).Pairwise (· < ·)
  then indexSubsetSum (projectionVector r x) else 0

theorem strictlySorted_affineList_finiteAffineUnion {m : ℕ}
    (L : List ((Fin m → ℝ) →ᵃ[ℝ] ℝ)) :
    FiniteAffineUnion {x : Fin m → ℝ | (L.map (fun f => f x)).Pairwise (· < ·)} := by
  induction L with
  | nil =>
    simpa using (finiteAffineUnion_univ : FiniteAffineUnion (Set.univ : Set (Fin m → ℝ)))
  | cons f L ih =>
    have hall := finiteAffineUnion_list_forall L
      (fun g => {x : Fin m → ℝ | f x < g x}) (fun g _ => finiteAffineUnion_lt f g)
    simpa only [List.map_cons, List.pairwise_cons, List.forall_mem_map, Set.inter_def,
      Set.mem_ofPred_eq] using hall.inter ih

theorem sourceCompositeWeightLabel_finiteAffineSimple (r : ℕ) :
    FiniteAffineSimple (sourceCompositeWeightLabel r) := by
  have hdomain := (weightH_affineList_finiteAffineUnion (projectionAffineList r)).inter
    (strictlySorted_affineList_finiteAffineUnion (projectionAffineList r))
  have hdomain' : FiniteAffineUnion {x : Fin r → ℝ |
      WeightH (projectionVector r x) ∧ (projectionVector r x).Pairwise (· < ·)} := by
    simpa only [Set.inter_def, Set.mem_ofPred_eq, projectionAffineList_eval] using hdomain
  exact FiniteAffineSimple.ite hdomain' (projectionSubsetCharge_finiteAffineSimple r)
    (finiteAffineSimple_const 0)

theorem sourceCompositeWeightLabel_abs_le (r : ℕ) (x : Fin r → ℝ) :
    |sourceCompositeWeightLabel r x| ≤ (2 : ℝ) ^ (r + 1) * (16 / 5) := by
  unfold sourceCompositeWeightLabel
  split_ifs
  · simpa only [projectionVector_length] using abs_indexSubsetSum_le (projectionVector r x)
  · simp only [abs_zero]
    positivity

theorem sourceCompositeWeightLabel_eq_charge {r : ℕ} {x : Fin r → ℝ}
    (hH : WeightH (projectionVector r x))
    (hs : (projectionVector r x).Pairwise (· < ·)) :
    sourceCompositeWeightLabel r x = indexSubsetSum (projectionVector r x) :=
  ite_eq_left ⟨hH, hs⟩

theorem sourceCompositeWeightLabel_nonzero_support {r : ℕ} {x : Fin r → ℝ}
    (hx : sourceCompositeWeightLabel r x ≠ 0) :
    WeightH (projectionVector r x) ∧ (projectionVector r x).Pairwise (· < ·) ∧
      indexSubsetSum (projectionVector r x) ≠ 0 := by
  have hd : WeightH (projectionVector r x) ∧ (projectionVector r x).Pairwise (· < ·) := by
    by_contra h
    exact hx (by simp only [sourceCompositeWeightLabel, ite_eq_right h])
  refine ⟨hd.1, hd.2, ?_⟩
  rwa [← sourceCompositeWeightLabel_eq_charge hd.1 hd.2]

theorem sourceCompositeWeightLabel_nonzero_coordinates_gt_eighth {r : ℕ}
    {x : Fin r → ℝ} (hx : sourceCompositeWeightLabel r x ≠ 0) :
    ∀ z ∈ projectionVector r x, (1 / 8 : ℝ) < z := by
  have hd := sourceCompositeWeightLabel_nonzero_support hx
  intro z hz
  by_contra hsmall
  exact hd.2.2 (indexSubsetSum_eq_zero_of_small_coordinate hd.1
    ⟨z, hz, le_of_not_gt hsmall⟩)

theorem sourceCompositeWeightLabel_nonzero_dimension_range {r : ℕ}
    {x : Fin r → ℝ} (hx : sourceCompositeWeightLabel r x ≠ 0) :
    2 ≤ r ∧ r ≤ 6 := by
  have hd := sourceCompositeWeightLabel_nonzero_support hx
  have htwo : 2 ≤ r + 1 := by simpa only [projectionVector_length] using hd.1.2.2
  have hnotTwo : r + 1 ≠ 2 := by
    intro hlen
    have hloglen : (projectionVector r x).length = 2 := by rw [projectionVector_length, hlen]
    obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hloglen
    apply hd.2.2
    rw [hab]
    exact indexSubsetSum_two_eq_zero (by simpa only [hab] using hd.1)
  have hltEight : r + 1 < 8 := by
    by_contra h
    apply hd.2.2
    apply indexSubsetSum_eq_zero_of_length_ge_eight hd.1
    rw [projectionVector_length]
    omega
  omega

theorem sourceCompositeWeightLabel_on_actualTuple {r : ℕ} (s : Shell) (N : ℕ)
    (v : Fin (r + 1) → ℕ)
    (hv : (⟨r + 1, v⟩ : Σ k : ℕ, Fin k → ℕ) ∈ unprojectedCompositePrimeTuples s N) :
    sourceCompositeWeightLabel r (sourcePrimeTupleCoordinates (fun i => v i.castSucc)
      (v (Fin.last r))) = indexSubsetSum (logVector (∏ i, v i) ((∏ i, v i : ℕ) : ℝ)) := by
  have hp := unprojectedCompositePrimeTuples_prime s N _ hv
  have hs := unprojectedCompositePrimeTuples_strictMono s N _ hv
  rw [sourceCompositeWeightLabel_eq_charge
    (unprojectedCompositePrimeTuple_domain s N v hv).1
    (unprojectedCompositePrimeTuple_projection_strict s N v hv)]
  rw [sourceStrictPrimeTuple_projection_eq_logVector v hp hs]

theorem sourcePrimeTuple_projection_eq_ofFn {r : ℕ} (v : Fin (r + 1) → ℕ)
    (hp : ∀ i, (v i).Prime) :
    projectionVector r (sourcePrimeTupleCoordinates (fun i => v i.castSucc)
      (v (Fin.last r))) =
        List.ofFn (fun i => Real.log (v i) / Real.log (∏ j, v j : ℕ)) := by
  have hcoords : sourcePrimeTupleCoordinates (fun i : Fin r => v i.castSucc)
      (v (Fin.last r)) =
        fun i : Fin r => Real.log (v i.castSucc) / Real.log (∏ j, v j : ℕ) := by
    funext i
    unfold sourcePrimeTupleCoordinates
    rw [sourcePrimeTuple_split_product]
  rw [sourcePrimeTuple_projectionVector _ _ (fun i => hp i.castSucc) (hp (Fin.last r))]
  rw [hcoords, sourcePrimeTuple_split_product, List.ofFn_succ_last]

theorem sourceCompositeWeightLabel_primeTuple_nonzero_strict {r : ℕ}
    (v : Fin (r + 1) → ℕ) (hp : ∀ i, (v i).Prime)
    (hlabel : sourceCompositeWeightLabel r
      (sourcePrimeTupleCoordinates (fun i => v i.castSucc) (v (Fin.last r))) ≠ 0) :
    StrictMono v := by
  have hsort : (projectionVector r
      (sourcePrimeTupleCoordinates (fun i => v i.castSucc) (v (Fin.last r)))).Pairwise
        (· < ·) := by
    by_contra h
    exact hlabel (by simp [sourceCompositeWeightLabel, h])
  rw [sourcePrimeTuple_projection_eq_ofFn v hp] at hsort
  have hn : 1 < ∏ i, v i := by
    simpa only [sourcePrimeTuple_split_product] using sourcePrimeTupleProduct_gt_one
      (fun i : Fin r => v i.castSucc) (v (Fin.last r)) (fun i => hp i.castSucc)
      (hp (Fin.last r))
  have hlog : 0 < Real.log (∏ i, v i : ℕ) := Real.log_pos (by exact_mod_cast hn)
  intro i j hij
  have hdiv := List.pairwise_ofFn.mp hsort hij
  have hlt : Real.log (v i) < Real.log (v j) := (div_lt_div_iff_of_pos_right hlog).mp hdiv
  exact_mod_cast (Real.log_lt_log_iff (by exact_mod_cast (hp i).pos)
    (by exact_mod_cast (hp j).pos)).mp hlt

theorem sourceStrictPrimeTuple_composite {r : ℕ} (hr : 1 ≤ r)
    (v : Fin (r + 1) → ℕ) (hp : ∀ i, (v i).Prime) (hs : StrictMono v) :
    ¬ (∏ i, v i).Prime := by
  intro hn
  have hlen := sourceStrictPrimeTuple_factor_length v hp hs rfl
  rw [Nat.primeFactorsList_prime hn] at hlen
  simp only [List.length_singleton] at hlen
  omega

theorem allPrimeFactorsRough_of_logVector_weightH (n : ℕ) (hn : 1 < n)
    (hH : WeightH (logVector n n)) : AllPrimeFactorsRough n := by
  intro p hp hd
  apply (rough_threshold_iff_log p n hp.pos hn).mpr
  exact hH.2.1 _ (List.mem_map.mpr ⟨p,
    (Nat.mem_primeFactorsList (by omega)).mpr ⟨hp, hd⟩, rfl⟩)

/-- This identity holds on every strictly increasing prime tuple of composite
length, not only on the canonical carrier of nonzero source terms. -/
theorem unprojectedSource_eq_log_mul_label_of_strictPrimeTuple {r : ℕ}
    (s : Shell) (N : ℕ) (hr : 1 ≤ r) (v : Fin (r + 1) → ℕ)
    (hp : ∀ i, (v i).Prime) (hs : StrictMono v) :
    unprojectedSource s N (∏ i, v i) =
      if shellMem s N (∏ i, v i) then
        Real.log (∏ i, v i : ℕ) * sourceCompositeWeightLabel r
          (sourcePrimeTupleCoordinates (fun i => v i.castSucc) (v (Fin.last r)))
      else 0 := by
  have hn : 1 < ∏ i, v i := by
    simpa only [sourcePrimeTuple_split_product] using sourcePrimeTupleProduct_gt_one
      (fun i : Fin r => v i.castSucc) (v (Fin.last r)) (fun i => hp i.castSucc)
      (hp (Fin.last r))
  have hcomp := sourceStrictPrimeTuple_composite hr v hp hs
  have hsq := sourceStrictPrimeTuple_product_squarefree v hp hs
  have hsort := sourceStrictPrimeTuple_logVector_pairwise_lt v hp hs rfl hn
  rw [unprojectedSource_finite_factor_formula]
  unfold sourceCompositeWeightLabel
  rw [sourceStrictPrimeTuple_projection_eq_logVector v hp hs]
  by_cases hJ : shellMem s N (∏ i, v i)
  · rw [ite_eq_left hJ]
    by_cases hH : WeightH (logVector (∏ i, v i) ((∏ i, v i : ℕ) : ℝ))
    · have hsupport : unprojectedSourceFactorSupport s N (∏ i, v i) :=
        ⟨hJ, hn, allPrimeFactorsRough_of_logVector_weightH _ hn hH, hsq, Or.inr hH.1⟩
      rw [ite_eq_left hsupport, ite_eq_left ⟨hH, hsort⟩]
    · have hsupport : ¬ unprojectedSourceFactorSupport s N (∏ i, v i) :=
        fun h => hH (unprojectedFactorSupport_composite_weightH s N _ h hcomp)
      simp only [ite_eq_right hsupport, hH, false_and, ite_false, mul_zero]
  · have hsupport : ¬ unprojectedSourceFactorSupport s N (∏ i, v i) := fun h => hJ h.1
    rw [ite_eq_right hJ, ite_eq_right hsupport]

theorem actualSource_eq_unit_shell_log_mul_label_of_strictPrimeTuple {r : ℕ}
    (s : Shell) (N : ℕ) (hr : 1 ≤ r) (v : Fin (r + 1) → ℕ)
    (hp : ∀ i, (v i).Prime) (hs : StrictMono v) :
    actualSource s N (∏ i, v i) =
      if (∏ i, v i : ℕ).Coprime N ∧ shellMem s N (∏ i, v i) then
        Real.log (∏ i, v i : ℕ) * sourceCompositeWeightLabel r
          (sourcePrimeTupleCoordinates (fun i => v i.castSucc) (v (Fin.last r)))
      else 0 := by
  rw [actualSource_eq_unitProjected_unprojected,
    unprojectedSource_eq_log_mul_label_of_strictPrimeTuple s N hr v hp hs]
  split_ifs <;> aesop

/-- The canonical-order mask makes the identity valid on the entire prime
rectangle, including repeated and unsorted tuples. -/
theorem strictMaskedUnprojectedSource_eq_shell_log_mul_label {r : ℕ}
    (s : Shell) (N : ℕ) (hr : 1 ≤ r) (v : Fin (r + 1) → ℕ)
    (hp : ∀ i, (v i).Prime) :
    (if StrictMono v then unprojectedSource s N (∏ i, v i) else 0) =
      if shellMem s N (∏ i, v i) then
        Real.log (∏ i, v i : ℕ) * sourceCompositeWeightLabel r
          (sourcePrimeTupleCoordinates (fun i => v i.castSucc) (v (Fin.last r)))
      else 0 := by
  by_cases hs : StrictMono v
  · rw [ite_eq_left hs]
    exact unprojectedSource_eq_log_mul_label_of_strictPrimeTuple s N hr v hp hs
  · have hz : sourceCompositeWeightLabel r
        (sourcePrimeTupleCoordinates (fun i => v i.castSucc) (v (Fin.last r))) = 0 := by
      by_contra h
      exact hs (sourceCompositeWeightLabel_primeTuple_nonzero_strict v hp h)
    simp only [ite_eq_right hs, hz, mul_zero, ite_self]

/-- Strict positive and zero tests suffice for every exact affine cell. -/
def SourceAffineSignsAgree {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : Finset (E →ᵃ[ℝ] ℝ)) (x y : E) : Prop :=
  ∀ f ∈ F, (0 < f x ↔ 0 < f y) ∧ (f x = 0 ↔ f y = 0)

theorem FiniteAffineUnion.exists_proper_signFaces {E : Type*}
    [AddCommGroup E] [Module ℝ E] {S : Set E} (hS : FiniteAffineUnion S) :
    ∃ H : Finset (E →ᵃ[ℝ] ℝ), (∀ f ∈ H, f.linear ≠ 0) ∧
      ∀ x y, SourceAffineSignsAgree H x y → (x ∈ S ↔ y ∈ S) := by
  obtain ⟨n, F, G, hcell⟩ := hS
  let allFaces := (Finset.univ.biUnion F) ∪ (Finset.univ.biUnion G)
  refine ⟨allFaces.filter (fun f => f.linear ≠ 0), ?_, ?_⟩
  · intro f hf
    exact (Finset.mem_filter.mp hf).2
  · intro x y hsign
    have heach (f : E →ᵃ[ℝ] ℝ) (hf : f ∈ allFaces) :
        (0 < f x ↔ 0 < f y) ∧ (f x = 0 ↔ f y = 0) := by
      by_cases hlin : f.linear = 0
      · obtain ⟨c, rfl⟩ := f.linear_eq_zero_iff_exists_const.mp hlin
        simp only [AffineMap.const_apply, iff_self, and_self]
      · exact hsign f (Finset.mem_filter.mpr ⟨hf, hlin⟩)
    have hF (i : Fin n) (f : E →ᵃ[ℝ] ℝ) (hf : f ∈ F i) :=
      heach f (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hf⟩))
    have hG (i : Fin n) (g : E →ᵃ[ℝ] ℝ) (hg : g ∈ G i) :=
      heach g (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hg⟩))
    have hsame (i : Fin n) : x ∈ affineCell (F i) (G i) ↔
        y ∈ affineCell (F i) (G i) := by
      constructor
      · rintro ⟨ha, hb⟩
        exact ⟨fun f hf => (hF i f hf).1.mp (ha f hf),
          fun g hg => (hG i g hg).2.mp (hb g hg)⟩
      · rintro ⟨ha, hb⟩
        exact ⟨fun f hf => (hF i f hf).1.mpr (ha f hf),
          fun g hg => (hG i g hg).2.mpr (hb g hg)⟩
    rw [hcell x, hcell y]
    exact exists_congr hsame

theorem FiniteAffineSimple.exists_proper_signFaces {E : Type*}
    [AddCommGroup E] [Module ℝ E] {w : E → ℝ} (hw : FiniteAffineSimple w) :
    ∃ H : Finset (E →ᵃ[ℝ] ℝ), (∀ f ∈ H, f.linear ≠ 0) ∧
      ∀ x y, SourceAffineSignsAgree H x y → w x = w y := by
  let F : ℝ → Finset (E →ᵃ[ℝ] ℝ) := fun c =>
    (FiniteAffineUnion.exists_proper_signFaces (hw.2 c)).choose
  have hF (c : ℝ) := (FiniteAffineUnion.exists_proper_signFaces (hw.2 c)).choose_spec
  refine ⟨hw.1.toFinset.biUnion F, ?_, ?_⟩
  · intro f hf
    obtain ⟨c, hc, hf⟩ := Finset.mem_biUnion.mp hf
    exact (hF c).1 f hf
  · intro x y hsign
    have hx : w x ∈ hw.1.toFinset := by
      exact hw.1.mem_toFinset.mpr ⟨x, rfl⟩
    have hsign' : SourceAffineSignsAgree (F (w x)) x y := by
      intro f hf
      exact hsign f (Finset.mem_biUnion.mpr ⟨w x, hx, hf⟩)
    exact ((hF (w x)).2 x y hsign').mp rfl |>.symm

def sourceWeightLabelFaces (r : ℕ) : Finset ((Fin r → ℝ) →ᵃ[ℝ] ℝ) :=
  (FiniteAffineSimple.exists_proper_signFaces
    (sourceCompositeWeightLabel_finiteAffineSimple r)).choose

theorem sourceWeightLabelFaces_proper (r : ℕ) :
    ∀ f ∈ sourceWeightLabelFaces r, f.linear ≠ 0 :=
  (FiniteAffineSimple.exists_proper_signFaces
    (sourceCompositeWeightLabel_finiteAffineSimple r)).choose_spec.1

theorem sourceCompositeWeightLabel_eq_of_signsAgree (r : ℕ) (x y : Fin r → ℝ)
    (h : SourceAffineSignsAgree (sourceWeightLabelFaces r) x y) :
    sourceCompositeWeightLabel r x = sourceCompositeWeightLabel r y :=
  (FiniteAffineSimple.exists_proper_signFaces
    (sourceCompositeWeightLabel_finiteAffineSimple r)).choose_spec.2 x y h

end GoldbachChowla
