import GoldbachChowla.Analytic.SourceWeightLabelStability
import GoldbachChowla.Analytic.SourceAffineFaceLocalization

/-! Finite connections between the actual source-label faces and the
physical moving-grid face envelopes.  Weak closed-side crossings include
all zero and tangent points.  Good boxes have a single actual label, and
every point in a bad box belongs to one of the finitely many merged face
envelopes. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

def sourceWeightLabelFacePivot {r : ℕ} (f : (Fin r → ℝ) →ᵃ[ℝ] ℝ) : Fin (r + 1) :=
  if h : f.linear ≠ 0 then (sourceWeightFaceLiftCoefficients_nonzero f h).choose
  else Fin.last r

theorem sourceWeightLabelFacePivot_ne_zero (r : ℕ)
    (f : (Fin r → ℝ) →ᵃ[ℝ] ℝ) (hf : f ∈ sourceWeightLabelFaces r) :
    sourceWeightFaceLiftCoefficients f (sourceWeightLabelFacePivot f) ≠ 0 := by
  have hlin := sourceWeightLabelFaces_proper r f hf
  simp only [sourceWeightLabelFacePivot, dif_pos hlin]
  exact (sourceWeightFaceLiftCoefficients_nonzero f hlin).choose_spec

theorem sourceAffineFaceForm_weightFaceLift {r : ℕ}
    (f : (Fin r → ℝ) →ᵃ[ℝ] ℝ) (z : Fin (r + 1) → ℝ) :
    sourceAffineFaceForm (sourceWeightFaceLiftCoefficients f) z = sourceWeightFaceLift f z :=
  (sourceWeightFaceLift_apply f z).symm

def sourceWeightLabelBadLogBox {r : ℕ} (B : SourceLogBox (r + 1)) : Prop :=
  ∃ f ∈ sourceWeightLabelFaces r, B.CrossesAffineFace (sourceWeightFaceLiftCoefficients f)

def sourceWeightLabelGoodBoxes {r : ℕ} {ι : Type*}
    (F : Finset ι) (B : ι → SourceLogBox (r + 1)) : Finset ι :=
  F.filter (fun b => ¬ sourceWeightLabelBadLogBox (B b))

def sourceWeightLabelBadBoxes {r : ℕ} {ι : Type*}
    (F : Finset ι) (B : ι → SourceLogBox (r + 1)) : Finset ι :=
  F.filter (fun b => sourceWeightLabelBadLogBox (B b))

theorem mem_sourceWeightLabelGoodBoxes_iff {r : ℕ} {ι : Type*}
    (F : Finset ι) (B : ι → SourceLogBox (r + 1)) (b : ι) :
    b ∈ sourceWeightLabelGoodBoxes F B ↔ b ∈ F ∧ ¬ sourceWeightLabelBadLogBox (B b) :=
  Finset.mem_filter

theorem mem_sourceWeightLabelBadBoxes_iff {r : ℕ} {ι : Type*}
    (F : Finset ι) (B : ι → SourceLogBox (r + 1)) (b : ι) :
    b ∈ sourceWeightLabelBadBoxes F B ↔ b ∈ F ∧ sourceWeightLabelBadLogBox (B b) :=
  Finset.mem_filter

theorem sourceWeightLabelBoxes_partition {r : ℕ} {ι : Type*}
    (F : Finset ι) (B : ι → SourceLogBox (r + 1)) :
    sourceWeightLabelGoodBoxes F B ∪ sourceWeightLabelBadBoxes F B = F := by
  ext b
  simp only [Finset.mem_union, mem_sourceWeightLabelGoodBoxes_iff,
    mem_sourceWeightLabelBadBoxes_iff]
  tauto

theorem sourceWeightLabelBoxes_disjoint {r : ℕ} {ι : Type*}
    (F : Finset ι) (B : ι → SourceLogBox (r + 1)) :
    Disjoint (sourceWeightLabelGoodBoxes F B) (sourceWeightLabelBadBoxes F B) := by
  apply Finset.disjoint_left.mpr
  intro b hg hb
  have hg' := (mem_sourceWeightLabelGoodBoxes_iff F B b).mp hg
  have hb' := (mem_sourceWeightLabelBadBoxes_iff F B b).mp hb
  exact hg'.2 hb'.2

theorem sourceWeightLabelGoodLogBox_of_not_bad {r : ℕ} (B : SourceLogBox (r + 1))
    (hB : ¬ sourceWeightLabelBadLogBox B) : sourceWeightLabelGoodLogBox B.lower B.upper := by
  intro f hf z hz hzero
  apply hB
  have hform := (sourceAffineFaceForm_weightFaceLift f z).trans hzero
  exact ⟨f, hf, z, z, hz.1, hz.1, hform.le, hform.ge⟩

theorem sourceCompositeWeightLabel_constant_on_nonCrossingLogBox {r : ℕ}
    (B : SourceLogBox (r + 1)) (hB : ¬ sourceWeightLabelBadLogBox B)
    (z w : Fin (r + 1) → ℝ) (hz : B.Contains z) (hw : B.Contains w)
    (hzt : 0 < ∑ j, z j) (hwt : 0 < ∑ j, w j) :
    sourceCompositeWeightLabel r (sourceNormalizedLogCoordinates z) =
      sourceCompositeWeightLabel r (sourceNormalizedLogCoordinates w) :=
  sourceCompositeWeightLabel_constant_on_goodLogBox B.lower B.upper
    (sourceWeightLabelGoodLogBox_of_not_bad B hB) z w ⟨hz, hzt⟩ ⟨hw, hwt⟩

theorem sourceCompositeWeightLabel_primeTuples_eq_on_goodBox {r : ℕ} {ι : Type*}
    (F : Finset ι) (B : ι → SourceLogBox (r + 1)) (b : ι)
    (hb : b ∈ sourceWeightLabelGoodBoxes F B)
    (v w : Fin (r + 1) → ℕ) (hv : ∀ i, (v i).Prime) (hw : ∀ i, (w i).Prime)
    (hvbox : (B b).Contains (fun i => Real.log (v i)))
    (hwbox : (B b).Contains (fun i => Real.log (w i)))
    (hvt : 0 < ∑ i, Real.log (v i)) (hwt : 0 < ∑ i, Real.log (w i)) :
    sourceCompositeWeightLabel r
        (sourcePrimeTupleCoordinates (fun i => v i.castSucc) (v (Fin.last r))) =
      sourceCompositeWeightLabel r
        (sourcePrimeTupleCoordinates (fun i => w i.castSucc) (w (Fin.last r))) := by
  have hgood := sourceWeightLabelGoodLogBox_of_not_bad (B b)
    ((mem_sourceWeightLabelGoodBoxes_iff F B b).mp hb).2
  exact sourceCompositeWeightLabel_primeTuples_eq_on_goodLogBox
    (B b).lower (B b).upper hgood v w hv hw ⟨hvbox, hvt⟩ ⟨hwbox, hwt⟩

def sourceWeightLabelBadBoxPoint {r : ℕ} {ι : Type*}
    (F : Finset ι) (B : ι → SourceLogBox (r + 1)) (p : Fin (r + 1) → ℕ) : Prop :=
  (∀ i, (p i).Prime) ∧ ∃ b ∈ sourceWeightLabelBadBoxes F B,
    (B b).Contains (fun i => Real.log (p i))

/-- The finite face union is taken before arithmetic counting. -/
theorem sourceWeightLabelBadBoxPoint_iff_faceUnion {r : ℕ} {ι : Type*}
    (F : Finset ι) (B : ι → SourceLogBox (r + 1)) (p : Fin (r + 1) → ℕ) :
    sourceWeightLabelBadBoxPoint F B p ↔ ∃ f ∈ sourceWeightLabelFaces r,
      sourceCrossingAffineFacePoint F B (sourceWeightFaceLiftCoefficients f) p := by
  constructor
  · rintro ⟨hp, b, hb, hpb⟩
    obtain ⟨hbF, f, hf, hcross⟩ := (mem_sourceWeightLabelBadBoxes_iff F B b).mp hb
    exact ⟨f, hf, hp, b, hbF, hpb, hcross⟩
  · rintro ⟨f, hf, hp, b, hb, hpb, hcross⟩
    exact ⟨hp, b, (mem_sourceWeightLabelBadBoxes_iff F B b).mpr
      ⟨hb, f, hf, hcross⟩, hpb⟩

theorem sourceWeightLabel_face_zero_makes_bad {r : ℕ} (B : SourceLogBox (r + 1))
    (f : (Fin r → ℝ) →ᵃ[ℝ] ℝ) (hf : f ∈ sourceWeightLabelFaces r)
    (z : Fin (r + 1) → ℝ) (hz : B.Contains z) (hzero : sourceWeightFaceLift f z = 0) :
    sourceWeightLabelBadLogBox B := by
  have hform := (sourceAffineFaceForm_weightFaceLift f z).trans hzero
  exact ⟨f, hf, z, z, hz, hz, hform.le, hform.ge⟩

theorem sourceWeightLabelBadLogBox_of_not_good {r : ℕ} (B : SourceLogBox (r + 1))
    (hB : ¬ sourceWeightLabelGoodLogBox B.lower B.upper) : sourceWeightLabelBadLogBox B := by
  unfold sourceWeightLabelGoodLogBox at hB
  push Not at hB
  obtain ⟨f, hf, z, hz, hzero⟩ := hB
  exact sourceWeightLabel_face_zero_makes_bad B f hf z hz.1 hzero

theorem sourceWeightLabelBadBoxPoint_of_not_good {r : ℕ} {ι : Type*}
    (F : Finset ι) (B : ι → SourceLogBox (r + 1)) (p : Fin (r + 1) → ℕ)
    (hp : ∀ i, (p i).Prime) (b : ι) (hb : b ∈ F)
    (hpb : (B b).Contains (fun i => Real.log (p i)))
    (hbad : ¬ sourceWeightLabelGoodLogBox (B b).lower (B b).upper) :
    sourceWeightLabelBadBoxPoint F B p := by
  exact ⟨hp, b, (mem_sourceWeightLabelBadBoxes_iff F B b).mpr
    ⟨hb, sourceWeightLabelBadLogBox_of_not_good (B b) hbad⟩, hpb⟩

end GoldbachChowla
