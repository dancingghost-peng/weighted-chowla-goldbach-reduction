import GoldbachChowla.Weight.Geometry
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! The actual subset face at the WeightLow threshold `7/16`.
Finite families are merged by an existential union before any arithmetic
counting. A crossing logarithmic box lies in one common lifted face strip. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

def sourceSubsetFaceLift {r : ℕ} (S : Finset (Fin r)) (i : Fin r) : ℝ :=
  (if i ∈ S then 1 else 0) - weightTheta

def sourceSubsetFaceForm {r : ℕ} (S : Finset (Fin r)) (z : Fin r → ℝ) : ℝ :=
  ∑ i, sourceSubsetFaceLift S i * z i

def sourceSubsetFaceL1 {r : ℕ} (S : Finset (Fin r)) : ℝ :=
  ∑ i, |sourceSubsetFaceLift S i|

def sourceLogTotal {r : ℕ} (z : Fin r → ℝ) : ℝ := ∑ i, z i

def sourceSubsetNormalizedSum {r : ℕ} (S : Finset (Fin r)) (z : Fin r → ℝ) : ℝ :=
  ∑ i ∈ S, z i / sourceLogTotal z

theorem sourceSubsetFaceLift_ne_zero {r : ℕ} (S : Finset (Fin r)) (i : Fin r) :
    sourceSubsetFaceLift S i ≠ 0 := by
  unfold sourceSubsetFaceLift weightTheta
  split_ifs <;> norm_num

theorem sourceSubsetFaceLift_last {k : ℕ} (S : Finset (Fin (k + 1))) :
    sourceSubsetFaceLift S (Fin.last k) =
      if Fin.last k ∈ S then (9 / 16 : ℝ) else -(7 / 16 : ℝ) := by
  unfold sourceSubsetFaceLift weightTheta
  split_ifs <;> norm_num

theorem sourceSubsetFaceL1_nonneg {r : ℕ} (S : Finset (Fin r)) :
    0 ≤ sourceSubsetFaceL1 S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem sourceSubsetFaceForm_eq_sub {r : ℕ} (S : Finset (Fin r)) (z : Fin r → ℝ) :
    sourceSubsetFaceForm S z = (∑ i ∈ S, z i) - weightTheta * sourceLogTotal z := by
  have hsum : (∑ i, (if i ∈ S then (1 : ℝ) else 0) * z i) = ∑ i ∈ S, z i := by
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    simp
  simp only [sourceSubsetFaceForm, sourceSubsetFaceLift, sub_mul,
    Finset.sum_sub_distrib, hsum, sourceLogTotal, Finset.mul_sum]

theorem sourceSubsetFace_normalized_identity {r : ℕ}
    (S : Finset (Fin r)) (z : Fin r → ℝ) (hz : sourceLogTotal z ≠ 0) :
    sourceSubsetNormalizedSum S z - weightTheta =
      sourceSubsetFaceForm S z / sourceLogTotal z := by
  rw [sourceSubsetFaceForm_eq_sub]
  unfold sourceSubsetNormalizedSum
  rw [← Finset.sum_div]
  field_simp [hz]

theorem sourceSubsetFace_nonpos_iff {r : ℕ}
    (S : Finset (Fin r)) (z : Fin r → ℝ) (hz : 0 < sourceLogTotal z) :
    sourceSubsetFaceForm S z ≤ 0 ↔ sourceSubsetNormalizedSum S z ≤ weightTheta := by
  have hid := sourceSubsetFace_normalized_identity S z hz.ne'
  constructor
  · intro h
    have hdiv := div_nonpos_of_nonpos_of_nonneg h hz.le
    linarith
  · intro h
    have hdiv : sourceSubsetFaceForm S z / sourceLogTotal z ≤ 0 := by linarith
    simpa only [zero_mul] using (div_le_iff₀ hz).mp hdiv

theorem sourceSubsetFace_nonneg_iff {r : ℕ}
    (S : Finset (Fin r)) (z : Fin r → ℝ) (hz : 0 < sourceLogTotal z) :
    0 ≤ sourceSubsetFaceForm S z ↔ weightTheta ≤ sourceSubsetNormalizedSum S z := by
  have hid := sourceSubsetFace_normalized_identity S z hz.ne'
  constructor
  · intro h
    have hdiv := div_nonneg h hz.le
    linarith
  · intro h
    have hdiv : 0 ≤ sourceSubsetFaceForm S z / sourceLogTotal z := by linarith
    simpa only [zero_mul] using (le_div_iff₀ hz).mp hdiv

theorem sourceSubsetFace_neg_iff {r : ℕ}
    (S : Finset (Fin r)) (z : Fin r → ℝ) (hz : 0 < sourceLogTotal z) :
    sourceSubsetFaceForm S z < 0 ↔ sourceSubsetNormalizedSum S z < weightTheta := by
  simpa only [not_le] using not_congr (sourceSubsetFace_nonneg_iff S z hz)

theorem sourceSubsetFace_zero_iff {r : ℕ}
    (S : Finset (Fin r)) (z : Fin r → ℝ) (hz : 0 < sourceLogTotal z) :
    sourceSubsetFaceForm S z = 0 ↔ sourceSubsetNormalizedSum S z = weightTheta := by
  constructor
  · intro h
    exact le_antisymm ((sourceSubsetFace_nonpos_iff S z hz).mp h.le)
      ((sourceSubsetFace_nonneg_iff S z hz).mp h.ge)
  · intro h
    exact le_antisymm ((sourceSubsetFace_nonpos_iff S z hz).mpr h.le)
      ((sourceSubsetFace_nonneg_iff S z hz).mpr h.ge)

theorem sourcePrimeTuple_logTotal_pos {k : ℕ} (p : Fin (k + 1) → ℕ)
    (hp : ∀ i, (p i).Prime) :
    0 < sourceLogTotal (fun i => Real.log (p i : ℝ)) := by
  apply Finset.sum_pos
  · intro i hi
    exact Real.log_pos (by exact_mod_cast (hp i).one_lt)
  · exact Finset.univ_nonempty

theorem sourcePrimeTuple_logTotal_eq_log_product {r : ℕ} (p : Fin r → ℕ)
    (hp : ∀ i, (p i).Prime) :
    sourceLogTotal (fun i => Real.log (p i : ℝ)) = Real.log ((∏ i, p i : ℕ) : ℝ) := by
  have hlog := Real.log_prod (s := Finset.univ) (f := fun i => (p i : ℝ))
    (fun i _ => by exact_mod_cast (hp i).ne_zero)
  simpa only [sourceLogTotal, Nat.cast_prod] using hlog.symm

theorem sourceSubsetFace_prime_normalized_identity {k : ℕ}
    (S : Finset (Fin (k + 1))) (p : Fin (k + 1) → ℕ)
    (hp : ∀ i, (p i).Prime) :
    (∑ i ∈ S, Real.log (p i : ℝ) / Real.log ((∏ j, p j : ℕ) : ℝ)) - weightTheta =
      sourceSubsetFaceForm S (fun i => Real.log (p i : ℝ)) /
        Real.log ((∏ j, p j : ℕ) : ℝ) := by
  have h := sourceSubsetFace_normalized_identity S (fun i => Real.log (p i : ℝ))
    (sourcePrimeTuple_logTotal_pos p hp).ne'
  simpa only [sourceSubsetNormalizedSum, sourcePrimeTuple_logTotal_eq_log_product p hp] using h

structure SourceLogBox (r : ℕ) where
  lower : Fin r → ℝ
  upper : Fin r → ℝ

def SourceLogBox.Contains {r : ℕ} (B : SourceLogBox r) (z : Fin r → ℝ) : Prop :=
  ∀ i, B.lower i ≤ z i ∧ z i ≤ B.upper i

def SourceLogBox.WidthLe {r : ℕ} (B : SourceLogBox r) (δ : ℝ) : Prop :=
  ∀ i, B.upper i - B.lower i ≤ δ

/-- Both witnesses are real logarithmic coordinates with positive total,
and their normalized subset sums lie on opposite closed sides of the
actual WeightLow boundary. -/
def SourceLogBox.CrossesSubsetFace {r : ℕ} (B : SourceLogBox r)
    (S : Finset (Fin r)) : Prop :=
  ∃ zLo zHi : Fin r → ℝ, B.Contains zLo ∧ B.Contains zHi ∧
    0 < sourceLogTotal zLo ∧ 0 < sourceLogTotal zHi ∧
    sourceSubsetNormalizedSum S zLo ≤ weightTheta ∧
    weightTheta ≤ sourceSubsetNormalizedSum S zHi

def sourceCrossingSubsetFacePoint {r : ℕ} {ι : Type*}
    (F : Finset ι) (B : ι → SourceLogBox r) (S : Finset (Fin r))
    (p : Fin r → ℕ) : Prop :=
  (∀ i, (p i).Prime) ∧ ∃ j ∈ F,
    (B j).Contains (fun i => Real.log (p i : ℝ)) ∧ (B j).CrossesSubsetFace S

theorem sourceLogBox_abs_coordinate_sub_le {r : ℕ}
    (B : SourceLogBox r) (δ : ℝ) (hδ : B.WidthLe δ)
    (z w : Fin r → ℝ) (hz : B.Contains z) (hw : B.Contains w) (i : Fin r) :
    |z i - w i| ≤ δ := by
  apply abs_le.mpr
  constructor <;> have hzi := hz i <;> have hwi := hw i <;> have hwidth := hδ i <;> linarith

theorem sourceSubsetFaceForm_lipschitz {r : ℕ}
    (S : Finset (Fin r)) (z w : Fin r → ℝ) (δ : ℝ)
    (hzw : ∀ i, |z i - w i| ≤ δ) :
    |sourceSubsetFaceForm S z - sourceSubsetFaceForm S w| ≤ sourceSubsetFaceL1 S * δ := by
  have hid : sourceSubsetFaceForm S z - sourceSubsetFaceForm S w =
      ∑ i, sourceSubsetFaceLift S i * (z i - w i) := by
    simp only [sourceSubsetFaceForm, mul_sub, Finset.sum_sub_distrib]
  rw [hid]
  calc
    _ ≤ ∑ i, |sourceSubsetFaceLift S i * (z i - w i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |sourceSubsetFaceLift S i| * δ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hzw i) (abs_nonneg _)
    _ = sourceSubsetFaceL1 S * δ := by rw [sourceSubsetFaceL1, Finset.sum_mul]

theorem sourceLogBox_crossing_face_strip {r : ℕ}
    (B : SourceLogBox r) (S : Finset (Fin r)) (δ : ℝ)
    (hwidth : B.WidthLe δ) (hcross : B.CrossesSubsetFace S)
    (z : Fin r → ℝ) (hz : B.Contains z) :
    |sourceSubsetFaceForm S z| ≤ sourceSubsetFaceL1 S * δ := by
  obtain ⟨zLo, zHi, hzLo, hzHi, htotalLo, htotalHi, hsideLo, hsideHi⟩ := hcross
  have hlo := (sourceSubsetFace_nonpos_iff S zLo htotalLo).mpr hsideLo
  have hhi := (sourceSubsetFace_nonneg_iff S zHi htotalHi).mpr hsideHi
  have hLoDist := abs_le.mp (sourceSubsetFaceForm_lipschitz S z zLo δ
    (sourceLogBox_abs_coordinate_sub_le B δ hwidth z zLo hz hzLo))
  have hHiDist := abs_le.mp (sourceSubsetFaceForm_lipschitz S z zHi δ
    (sourceLogBox_abs_coordinate_sub_le B δ hwidth z zHi hz hzHi))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The whole finite union is enclosed once. Its bound contains no number
of boxes and does not sum the same arithmetic point over different boxes. -/
theorem sourceCrossingSubsetFacePoint_strip {r : ℕ} {ι : Type*}
    (F : Finset ι) (B : ι → SourceLogBox r) (S : Finset (Fin r)) (δ : ℝ)
    (hwidth : ∀ j ∈ F, (B j).WidthLe δ) (p : Fin r → ℕ)
    (hp : sourceCrossingSubsetFacePoint F B S p) :
    |sourceSubsetFaceForm S (fun i => Real.log (p i : ℝ))| ≤ sourceSubsetFaceL1 S * δ := by
  obtain ⟨_, j, hj, hpB, hcross⟩ := hp
  exact sourceLogBox_crossing_face_strip (B j) S δ (hwidth j hj) hcross _ hpB

end GoldbachChowla
