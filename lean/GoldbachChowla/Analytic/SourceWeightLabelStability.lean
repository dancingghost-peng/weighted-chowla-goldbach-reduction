import GoldbachChowla.Analytic.SourceWeightLabelFaces
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Pi

/-! Homogeneous logarithmic lifts of the actual source-label faces and
pointwise label stability on every closed logarithmic box that avoids those
faces.  The positive-total restriction is explicit and convex. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

def sourceNormalizedLogCoordinates {r : ℕ} (z : Fin (r + 1) → ℝ) : Fin r → ℝ :=
  fun i => z i.castSucc / ∑ j, z j

def sourceWeightFaceLiftCoefficients {r : ℕ} (f : (Fin r → ℝ) →ᵃ[ℝ] ℝ) :
    Fin (r + 1) → ℝ :=
  Fin.snoc (fun i => f.linear (Pi.single i 1) + f 0) (f 0)

def sourceWeightFaceLift {r : ℕ} (f : (Fin r → ℝ) →ᵃ[ℝ] ℝ) :
    (Fin (r + 1) → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j, sourceWeightFaceLiftCoefficients f j • LinearMap.proj j

theorem sourceNormalizedLogCoordinates_primeTuple {r : ℕ}
    (v : Fin (r + 1) → ℕ) (hp : ∀ i, (v i).Prime) :
    sourceNormalizedLogCoordinates (fun i => Real.log (v i)) =
      sourcePrimeTupleCoordinates (fun i => v i.castSucc) (v (Fin.last r)) := by
  have hsum : Real.log (∏ j, v j : ℕ) = ∑ j, Real.log (v j) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro i _
    exact_mod_cast (hp i).ne_zero
  funext i
  simp only [sourceNormalizedLogCoordinates, sourcePrimeTupleCoordinates,
    sourcePrimeTuple_split_product, hsum]

theorem sourceWeightFaceLift_apply {r : ℕ} (f : (Fin r → ℝ) →ᵃ[ℝ] ℝ)
    (z : Fin (r + 1) → ℝ) :
    sourceWeightFaceLift f z = ∑ j, sourceWeightFaceLiftCoefficients f j * z j := by
  simp [sourceWeightFaceLift]

theorem sourceWeightFace_linear_expansion {r : ℕ} (f : (Fin r → ℝ) →ᵃ[ℝ] ℝ)
    (x : Fin r → ℝ) : f.linear x = ∑ i, f.linear (Pi.single i 1) * x i := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem sourceWeightFace_affine_expansion {r : ℕ} (f : (Fin r → ℝ) →ᵃ[ℝ] ℝ)
    (x : Fin r → ℝ) : f x = (∑ i, f.linear (Pi.single i 1) * x i) + f 0 := by
  have hd := congrFun f.decomp x
  change f x = f.linear x + f 0 at hd
  rw [hd, sourceWeightFace_linear_expansion]

theorem sourceWeightFaceLiftCoefficients_nonzero {r : ℕ}
    (f : (Fin r → ℝ) →ᵃ[ℝ] ℝ) (hf : f.linear ≠ 0) :
    ∃ j, sourceWeightFaceLiftCoefficients f j ≠ 0 := by
  by_contra h
  push Not at h
  have hc : f 0 = 0 := by
    simpa only [sourceWeightFaceLiftCoefficients, Fin.snoc_last] using h (Fin.last r)
  have ha (i : Fin r) : f.linear (Pi.single i 1) = 0 := by
    simpa only [sourceWeightFaceLiftCoefficients, Fin.snoc_castSucc, hc, add_zero] using
      h i.castSucc
  apply hf
  apply LinearMap.ext
  intro x
  rw [sourceWeightFace_linear_expansion]
  simp only [ha, zero_mul, Finset.sum_const_zero, LinearMap.zero_apply]

theorem sourceWeightFaceLift_eq_total_mul {r : ℕ} (f : (Fin r → ℝ) →ᵃ[ℝ] ℝ)
    (z : Fin (r + 1) → ℝ) (hZ : (∑ j, z j) ≠ 0) :
    sourceWeightFaceLift f z =
      (∑ j, z j) * f (sourceNormalizedLogCoordinates z) := by
  rw [sourceWeightFaceLift_apply, sourceWeightFace_affine_expansion]
  have hnorm :
      (∑ i : Fin r, f.linear (Pi.single i 1) * sourceNormalizedLogCoordinates z i) =
        (∑ i : Fin r, f.linear (Pi.single i 1) * z i.castSucc) / (∑ j, z j) := by
    simp only [sourceNormalizedLogCoordinates, mul_div_assoc, Finset.sum_div]
  rw [hnorm]
  have hsplit : (∑ i : Fin r, z i.castSucc) + z (Fin.last r) = ∑ j, z j :=
    (Fin.sum_univ_castSucc z).symm
  calc
    (∑ j, sourceWeightFaceLiftCoefficients f j * z j) =
        (∑ i : Fin r, f.linear (Pi.single i 1) * z i.castSucc) +
          f 0 * ((∑ i : Fin r, z i.castSucc) + z (Fin.last r)) := by
      rw [Fin.sum_univ_castSucc]
      simp only [sourceWeightFaceLiftCoefficients, Fin.snoc_castSucc, Fin.snoc_last,
        add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    _ = _ := by rw [hsplit]; field_simp [hZ]

theorem sourceWeightFaceLift_pos_iff {r : ℕ} (f : (Fin r → ℝ) →ᵃ[ℝ] ℝ)
    (z : Fin (r + 1) → ℝ) (hZ : 0 < ∑ j, z j) :
    0 < sourceWeightFaceLift f z ↔ 0 < f (sourceNormalizedLogCoordinates z) := by
  rw [sourceWeightFaceLift_eq_total_mul f z hZ.ne', mul_pos_iff_of_pos_left hZ]

theorem sourceWeightFaceLift_zero_iff {r : ℕ} (f : (Fin r → ℝ) →ᵃ[ℝ] ℝ)
    (z : Fin (r + 1) → ℝ) (hZ : (∑ j, z j) ≠ 0) :
    sourceWeightFaceLift f z = 0 ↔ f (sourceNormalizedLogCoordinates z) = 0 := by
  rw [sourceWeightFaceLift_eq_total_mul f z hZ, mul_eq_zero, or_iff_right hZ]

theorem sourceCompositeWeightLabel_eq_of_liftedSigns {r : ℕ}
    (z w : Fin (r + 1) → ℝ) (hz : 0 < ∑ j, z j) (hw : 0 < ∑ j, w j)
    (hfaces : ∀ f ∈ sourceWeightLabelFaces r,
      (0 < sourceWeightFaceLift f z ↔ 0 < sourceWeightFaceLift f w) ∧
        (sourceWeightFaceLift f z = 0 ↔ sourceWeightFaceLift f w = 0)) :
    sourceCompositeWeightLabel r (sourceNormalizedLogCoordinates z) =
      sourceCompositeWeightLabel r (sourceNormalizedLogCoordinates w) := by
  apply sourceCompositeWeightLabel_eq_of_signsAgree
  intro f hf
  simpa only [sourceWeightFaceLift_pos_iff f z hz, sourceWeightFaceLift_pos_iff f w hw,
    sourceWeightFaceLift_zero_iff f z hz.ne', sourceWeightFaceLift_zero_iff f w hw.ne'] using
      hfaces f hf

/-- A linear form which does not vanish on a convex set has a fixed strict
sign on that set.  This is an algebraic segment argument. -/
theorem sourceLinearForm_pos_iff_on_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) (f : E →ₗ[ℝ] ℝ)
    (havoid : ∀ x ∈ S, f x ≠ 0) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    0 < f x ↔ 0 < f y := by
  have hnopposite {u v : E} (hu : u ∈ S) (hv : v ∈ S)
      (hup : 0 < f u) (hvn : f v < 0) : False := by
    have hd : 0 < f u - f v := by linarith
    let a := -f v / (f u - f v)
    let b := f u / (f u - f v)
    have ha : 0 ≤ a := div_nonneg (by linarith) hd.le
    have hb : 0 ≤ b := div_nonneg hup.le hd.le
    have hab : a + b = 1 := by dsimp [a, b]; field_simp [hd.ne']; ring
    have hm : a • u + b • v ∈ S := hS hu hv ha hb hab
    apply havoid _ hm
    simp only [map_add, map_smul, smul_eq_mul]
    dsimp [a, b]
    field_simp [hd.ne']
    ring
  constructor
  · intro hp
    by_contra hq
    have hn : f y < 0 := lt_of_le_of_ne (le_of_not_gt hq) (havoid y hy)
    exact hnopposite hx hy hp hn
  · intro hp
    by_contra hq
    have hn : f x < 0 := lt_of_le_of_ne (le_of_not_gt hq) (havoid x hx)
    exact hnopposite hy hx hp hn

def sourcePositiveLogBox {k : ℕ} (lo hi : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {z | (∀ j, lo j ≤ z j ∧ z j ≤ hi j) ∧ 0 < ∑ j, z j}

theorem sourcePositiveLogBox_convex {k : ℕ} (lo hi : Fin k → ℝ) :
    Convex ℝ (sourcePositiveLogBox lo hi) := by
  intro z hz w hw a b ha hb hab
  constructor
  · intro j
    change lo j ≤ a * z j + b * w j ∧ a * z j + b * w j ≤ hi j
    constructor
    · calc
        lo j = a * lo j + b * lo j := by rw [← add_mul, hab, one_mul]
        _ ≤ a * z j + b * w j := add_le_add (mul_le_mul_of_nonneg_left (hz.1 j).1 ha)
          (mul_le_mul_of_nonneg_left (hw.1 j).1 hb)
    · calc
        a * z j + b * w j ≤ a * hi j + b * hi j :=
          add_le_add (mul_le_mul_of_nonneg_left (hz.1 j).2 ha)
            (mul_le_mul_of_nonneg_left (hw.1 j).2 hb)
        _ = hi j := by rw [← add_mul, hab, one_mul]
  · change 0 < ∑ j, (a * z j + b * w j)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hor : 0 < a ∨ 0 < b := by by_contra h; push Not at h; linarith
    rcases hor with hp | hp
    · exact add_pos_of_pos_of_nonneg (mul_pos hp hz.2) (mul_nonneg hb hw.2.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hz.2.le) (mul_pos hp hw.2)

def sourceWeightLabelGoodLogBox {r : ℕ} (lo hi : Fin (r + 1) → ℝ) : Prop :=
  ∀ f ∈ sourceWeightLabelFaces r, ∀ z ∈ sourcePositiveLogBox lo hi,
    sourceWeightFaceLift f z ≠ 0

theorem sourceCompositeWeightLabel_constant_on_goodLogBox {r : ℕ}
    (lo hi : Fin (r + 1) → ℝ) (hgood : sourceWeightLabelGoodLogBox lo hi)
    (z w : Fin (r + 1) → ℝ) (hz : z ∈ sourcePositiveLogBox lo hi)
    (hw : w ∈ sourcePositiveLogBox lo hi) :
    sourceCompositeWeightLabel r (sourceNormalizedLogCoordinates z) =
      sourceCompositeWeightLabel r (sourceNormalizedLogCoordinates w) := by
  apply sourceCompositeWeightLabel_eq_of_liftedSigns z w hz.2 hw.2
  intro f hf
  constructor
  · exact sourceLinearForm_pos_iff_on_convex (sourcePositiveLogBox_convex lo hi)
      (sourceWeightFaceLift f) (hgood f hf) hz hw
  · exact iff_of_false (hgood f hf z hz) (hgood f hf w hw)

theorem sourceCompositeWeightLabel_primeTuples_eq_on_goodLogBox {r : ℕ}
    (lo hi : Fin (r + 1) → ℝ) (hgood : sourceWeightLabelGoodLogBox lo hi)
    (v w : Fin (r + 1) → ℕ) (hv : ∀ i, (v i).Prime) (hw : ∀ i, (w i).Prime)
    (hvbox : (fun i => Real.log (v i)) ∈ sourcePositiveLogBox lo hi)
    (hwbox : (fun i => Real.log (w i)) ∈ sourcePositiveLogBox lo hi) :
    sourceCompositeWeightLabel r
        (sourcePrimeTupleCoordinates (fun i => v i.castSucc) (v (Fin.last r))) =
      sourceCompositeWeightLabel r
        (sourcePrimeTupleCoordinates (fun i => w i.castSucc) (w (Fin.last r))) := by
  simpa only [sourceNormalizedLogCoordinates_primeTuple v hv,
    sourceNormalizedLogCoordinates_primeTuple w hw] using
      sourceCompositeWeightLabel_constant_on_goodLogBox lo hi hgood _ _ hvbox hwbox

end GoldbachChowla
