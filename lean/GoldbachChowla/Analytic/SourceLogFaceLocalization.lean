import GoldbachChowla.Analytic.SourceSubsetFaceEnvelope
import GoldbachChowla.Analytic.SourcePrimeProductBands
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import GoldbachChowla.Analytic.SourceBVLogBounds

/-! Actual localization of the last prime coordinate near the true
WeightLow subset face. Both endpoints are constructed and clipped by
the product cutoff; the resulting count has no box-family cardinality. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open Filter

namespace GoldbachChowla

def sourceSubsetFaceTail {k : ℕ} (S : Finset (Fin (k + 1))) (x : Fin k → ℕ) : ℝ :=
  ∑ i, sourceSubsetFaceLift S i.castSucc * Real.log (x i : ℝ)

def sourceSubsetFaceCenter {k : ℕ} (S : Finset (Fin (k + 1))) (x : Fin k → ℕ) : ℝ :=
  -sourceSubsetFaceTail S x / sourceSubsetFaceLift S (Fin.last k)

def sourceSubsetFaceRadius {k : ℕ} (S : Finset (Fin (k + 1))) (δ : ℝ) : ℝ :=
  (sourceSubsetFaceL1 S * δ) / |sourceSubsetFaceLift S (Fin.last k)|

def sourceSubsetFaceBandCoefficient {k : ℕ} (S : Finset (Fin (k + 1))) (δ : ℝ) : ℝ :=
  Real.exp (2 * sourceSubsetFaceRadius S δ) - 1

def sourceSubsetFaceRate {k : ℕ} (S : Finset (Fin (k + 1))) : ℝ :=
  2 * sourceSubsetFaceL1 S / |sourceSubsetFaceLift S (Fin.last k)|

def sourceSubsetFaceSmallWidth {k : ℕ} (S : Finset (Fin (k + 1))) : ℝ :=
  1 / (1 + sourceSubsetFaceRate S)

def sourceSubsetFaceLinearConstant {k : ℕ} (S : Finset (Fin (k + 1))) : ℝ :=
  (Real.exp 1 - 1) * sourceSubsetFaceRate S

def sourceSubsetFaceEnvelopeConstant {k : ℕ} (S : Finset (Fin (k + 1))) : ℝ :=
  2 * (k.factorial : ℝ) * (sourceSubsetFaceLinearConstant S + 1)

def sourceSubsetFaceLower {k : ℕ} (N : ℕ) (S : Finset (Fin (k + 1)))
    (δ : ℝ) (x : Fin k → ℕ) : ℝ :=
  min ((N : ℝ) / ((∏ i, x i : ℕ) : ℝ))
    (Real.exp (sourceSubsetFaceCenter S x - sourceSubsetFaceRadius S δ))

def sourceSubsetFaceUpper {k : ℕ} (N : ℕ) (S : Finset (Fin (k + 1)))
    (δ : ℝ) (x : Fin k → ℕ) : ℝ :=
  min ((N : ℝ) / ((∏ i, x i : ℕ) : ℝ))
    (Real.exp (sourceSubsetFaceCenter S x + sourceSubsetFaceRadius S δ))

theorem sourceSubsetFaceForm_snoc {k : ℕ} (S : Finset (Fin (k + 1)))
    (x : Fin k → ℕ) (p : ℕ) :
    sourceSubsetFaceForm S (fun i => Real.log (((Fin.snoc x p : Fin (k + 1) → ℕ) i : ℕ) : ℝ)) =
      sourceSubsetFaceTail S x + sourceSubsetFaceLift S (Fin.last k) * Real.log (p : ℝ) := by
  unfold sourceSubsetFaceForm
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, sourceSubsetFaceTail]

theorem sourceSubsetFaceRadius_nonneg {k : ℕ}
    (S : Finset (Fin (k + 1))) (δ : ℝ) (hδ : 0 ≤ δ) :
    0 ≤ sourceSubsetFaceRadius S δ :=
  div_nonneg (mul_nonneg (sourceSubsetFaceL1_nonneg S) hδ) (abs_nonneg _)

theorem sourceSubsetFaceBandCoefficient_nonneg {k : ℕ}
    (S : Finset (Fin (k + 1))) (δ : ℝ) (hδ : 0 ≤ δ) :
    0 ≤ sourceSubsetFaceBandCoefficient S δ := by
  have h := Real.exp_le_exp.mpr
    (show 0 ≤ 2 * sourceSubsetFaceRadius S δ by
      exact mul_nonneg (by norm_num) (sourceSubsetFaceRadius_nonneg S δ hδ))
  simpa only [Real.exp_zero, sourceSubsetFaceBandCoefficient, sub_nonneg] using h

theorem sourceSubsetFaceRate_nonneg {k : ℕ} (S : Finset (Fin (k + 1))) :
    0 ≤ sourceSubsetFaceRate S :=
  div_nonneg (mul_nonneg (by norm_num) (sourceSubsetFaceL1_nonneg S)) (abs_nonneg _)

theorem sourceSubsetFaceSmallWidth_pos {k : ℕ} (S : Finset (Fin (k + 1))) :
    0 < sourceSubsetFaceSmallWidth S := by
  unfold sourceSubsetFaceSmallWidth
  have hrate := sourceSubsetFaceRate_nonneg S
  positivity

theorem sourceSubsetFaceLinearConstant_nonneg {k : ℕ} (S : Finset (Fin (k + 1))) :
    0 ≤ sourceSubsetFaceLinearConstant S := by
  have he : 1 ≤ Real.exp (1 : ℝ) := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (by norm_num : (0 : ℝ) ≤ 1)
  exact mul_nonneg (sub_nonneg.mpr he) (sourceSubsetFaceRate_nonneg S)

theorem sourceSubsetFaceEnvelopeConstant_pos {k : ℕ} (S : Finset (Fin (k + 1))) :
    0 < sourceSubsetFaceEnvelopeConstant S := by
  unfold sourceSubsetFaceEnvelopeConstant
  have hlinear := sourceSubsetFaceLinearConstant_nonneg S
  have hfact : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  positivity

theorem sourceExp_sub_one_le_unit_linear (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.exp s - 1 ≤ (Real.exp 1 - 1) * s := by
  have hconv : Real.exp ((1 - s) * 0 + s * 1) ≤
      (1 - s) * Real.exp 0 + s * Real.exp 1 :=
    convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (sub_nonneg.mpr hs1) hs (by ring)
  simp only [mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  nlinarith

theorem sourceSubsetFaceBandCoefficient_le_linear {k : ℕ}
    (S : Finset (Fin (k + 1))) (δ : ℝ) (hδ : 0 ≤ δ)
    (hsmall : δ ≤ sourceSubsetFaceSmallWidth S) :
    sourceSubsetFaceBandCoefficient S δ ≤ sourceSubsetFaceLinearConstant S * δ := by
  have hrate := sourceSubsetFaceRate_nonneg S
  have hden : 0 < 1 + sourceSubsetFaceRate S := by linarith
  have hsmall' : δ * (1 + sourceSubsetFaceRate S) ≤ 1 :=
    (le_div_iff₀ hden).mp hsmall
  have harg0 : 0 ≤ sourceSubsetFaceRate S * δ := mul_nonneg hrate hδ
  have harg1 : sourceSubsetFaceRate S * δ ≤ 1 := by nlinarith
  have hid : 2 * sourceSubsetFaceRadius S δ = sourceSubsetFaceRate S * δ := by
    unfold sourceSubsetFaceRadius sourceSubsetFaceRate
    ring
  unfold sourceSubsetFaceBandCoefficient
  rw [hid]
  exact (sourceExp_sub_one_le_unit_linear _ harg0 harg1).trans_eq (by
    unfold sourceSubsetFaceLinearConstant
    ring)

/-- Clipping both ends never needs a nonempty interval of arithmetic
points. This bound remains valid when the entire exponential band lies
above the product cutoff. -/
theorem sourceMin_exp_band_width (C t r : ℝ) (hC : 0 ≤ C) (hr : 0 ≤ r) :
    min C (Real.exp (t + r)) - min C (Real.exp (t - r)) ≤
      (Real.exp (2 * r) - 1) * C := by
  have hExpRatio : 1 ≤ Real.exp (2 * r) := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show 0 ≤ 2 * r by linarith)
  have horder : Real.exp (t - r) ≤ Real.exp (t + r) :=
    Real.exp_le_exp.mpr (by linarith)
  have hratio : Real.exp (t + r) = Real.exp (2 * r) * Real.exp (t - r) := by
    rw [← Real.exp_add]
    congr 1
    ring
  by_cases hlow : Real.exp (t - r) ≤ C
  · rw [min_eq_right hlow]
    calc
      _ ≤ Real.exp (t + r) - Real.exp (t - r) :=
        sub_le_sub_right (min_le_right _ _) _
      _ = (Real.exp (2 * r) - 1) * Real.exp (t - r) := by rw [hratio]; ring
      _ ≤ (Real.exp (2 * r) - 1) * C :=
        mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr hExpRatio)
  · have hClo : C ≤ Real.exp (t - r) := (lt_of_not_ge hlow).le
    rw [min_eq_left (hClo.trans horder), min_eq_left hClo, sub_self]
    exact mul_nonneg (sub_nonneg.mpr hExpRatio) hC

theorem sourceLogFace_exp_interval (c tail η : ℝ) (hc : c ≠ 0)
    (p : ℕ) (hp : 0 < p) (hnear : |tail + c * Real.log (p : ℝ)| ≤ η) :
    Real.exp (-tail / c - η / |c|) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (-tail / c + η / |c|) := by
  have hcabs : 0 < |c| := abs_pos.mpr hc
  have hdist : |Real.log (p : ℝ) - (-tail / c)| ≤ η / |c| := by
    apply (le_div_iff₀ hcabs).mpr
    calc
      _ = |tail + c * Real.log (p : ℝ)| := by
        rw [← abs_mul]
        congr 1
        field_simp [hc]
        ring
      _ ≤ η := hnear
  have hb := abs_le.mp hdist
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  constructor
  · calc
      _ ≤ Real.exp (Real.log (p : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = p := Real.exp_log hpr
  · calc
      (p : ℝ) = Real.exp (Real.log (p : ℝ)) := (Real.exp_log hpr).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem sourceSubsetFace_band_order {k : ℕ} (N : ℕ)
    (S : Finset (Fin (k + 1))) (δ : ℝ) (hδ : 0 ≤ δ) (x : Fin k → ℕ) :
    sourceSubsetFaceLower N S δ x ≤ sourceSubsetFaceUpper N S δ x := by
  unfold sourceSubsetFaceLower sourceSubsetFaceUpper
  apply min_le_min le_rfl
  apply Real.exp_le_exp.mpr
  have hr := sourceSubsetFaceRadius_nonneg S δ hδ
  linarith

theorem sourceSubsetFace_band_width {k : ℕ} (N : ℕ)
    (S : Finset (Fin (k + 1))) (δ : ℝ) (hδ : 0 ≤ δ) (x : Fin k → ℕ) :
    sourceSubsetFaceUpper N S δ x - sourceSubsetFaceLower N S δ x ≤
      sourceSubsetFaceBandCoefficient S δ * N / ((∏ i, x i : ℕ) : ℝ) := by
  have h := sourceMin_exp_band_width
    ((N : ℝ) / ((∏ i, x i : ℕ) : ℝ)) (sourceSubsetFaceCenter S x)
    (sourceSubsetFaceRadius S δ) (by positivity) (sourceSubsetFaceRadius_nonneg S δ hδ)
  simpa only [sourceSubsetFaceLower, sourceSubsetFaceUpper, sourceSubsetFaceBandCoefficient,
    div_eq_mul_inv, mul_assoc] using h

def sourceSubsetFaceCrossingFiber {k : ℕ} {ι : Type*}
    (F : Finset ι) (B : ι → SourceLogBox (k + 1)) (S : Finset (Fin (k + 1)))
    (N : ℕ) (P : (Fin k → ℕ) → Finset ℕ) (x : Fin k → ℕ) : Finset ℕ :=
  (P x).filter fun p => (∏ i, x i) * p ≤ N ∧
    sourceCrossingSubsetFacePoint F B S (Fin.snoc x p)

theorem sourceSubsetFace_crossing_fiber_band {k : ℕ} {ι : Type*}
    (F : Finset ι) (B : ι → SourceLogBox (k + 1)) (S : Finset (Fin (k + 1)))
    (N : ℕ) (P : (Fin k → ℕ) → Finset ℕ) (δ : ℝ)
    (hwidth : ∀ j ∈ F, (B j).WidthLe δ)
    (x : Fin k → ℕ) (hprime : ∀ i, (x i).Prime)
    (p : ℕ) (hp : p ∈ sourceSubsetFaceCrossingFiber F B S N P x) :
    sourceSubsetFaceLower N S δ x ≤ (p : ℝ) ∧
      (p : ℝ) ≤ sourceSubsetFaceUpper N S δ x := by
  obtain ⟨_, hprod, hpoint⟩ := Finset.mem_filter.mp hp
  have hlast : p.Prime := by simpa only [Fin.snoc_last] using hpoint.1 (Fin.last k)
  have hnear := sourceCrossingSubsetFacePoint_strip F B S δ hwidth (Fin.snoc x p) hpoint
  rw [sourceSubsetFaceForm_snoc] at hnear
  have hinterval := sourceLogFace_exp_interval (sourceSubsetFaceLift S (Fin.last k))
    (sourceSubsetFaceTail S x) (sourceSubsetFaceL1 S * δ)
    (sourceSubsetFaceLift_ne_zero S (Fin.last k)) p hlast.pos hnear
  have hprodpos : (0 : ℝ) < ((∏ i, x i : ℕ) : ℝ) := by
    exact_mod_cast sourcePrimeTuple_product_pos x hprime
  have hpCap : (p : ℝ) ≤ (N : ℝ) / ((∏ i, x i : ℕ) : ℝ) := by
    apply (le_div_iff₀ hprodpos).mpr
    have hprodreal : ((∏ i, x i : ℕ) : ℝ) * (p : ℝ) ≤ N := by exact_mod_cast hprod
    nlinarith
  constructor
  · exact (min_le_right _ _).trans hinterval.1
  · exact le_min hpCap hinterval.2

/-- One actual nonempty proper WeightLow face. The fibers contain the
union of every crossing box, rather than counting boxes with multiplicity.
Both exponential endpoints and their width have been discharged above. -/
theorem sourceSubsetFace_crossing_mass_le {k : ℕ} {ι : Type*}
    (F : Finset ι) (B : ι → SourceLogBox (k + 1)) (S : Finset (Fin (k + 1)))
    (_hSnonempty : S.Nonempty) (_hSproper : S ≠ Finset.univ)
    (δ : ℝ) (hδ : 0 ≤ δ) (hwidth : ∀ j ∈ F, (B j).WidthLe δ)
    (X : Finset (Fin k → ℕ)) (P : (Fin k → ℕ) → Finset ℕ) (N M : ℕ)
    (hprime : ∀ x ∈ X, ∀ i, (x i).Prime)
    (hprod : ∀ x ∈ X, (∏ i, x i) ≤ M) :
    (∑ x ∈ X, ((sourceSubsetFaceCrossingFiber F B S N P x).card : ℝ)) ≤
      (k.factorial : ℝ) * (sourceSubsetFaceBandCoefficient S δ * N *
        (1 + Real.log (M : ℝ)) + M) := by
  exact sourcePrimeTuples_located_axis_mass_le X
    (sourceSubsetFaceCrossingFiber F B S N P) N M
    (sourceSubsetFaceBandCoefficient S δ) (sourceSubsetFaceBandCoefficient_nonneg S δ hδ)
    (sourceSubsetFaceLower N S δ) (sourceSubsetFaceUpper N S δ) hprime hprod
    (fun x _ => sourceSubsetFace_band_order N S δ hδ x)
    (fun x hx p hp => sourceSubsetFace_crossing_fiber_band F B S N P δ hwidth x (hprime x hx) p hp)
    (fun x _ => sourceSubsetFace_band_width N S δ hδ x)

def sourceSubsetFaceCrossingTuples {k : ℕ} {ι : Type*}
    (F : Finset ι) (B : ι → SourceLogBox (k + 1)) (S : Finset (Fin (k + 1)))
    (N : ℕ) (X : Finset (Fin k → ℕ)) (P : (Fin k → ℕ) → Finset ℕ) :=
  X.sigma (sourceSubsetFaceCrossingFiber F B S N P)

theorem sourceSubsetFace_crossing_tuples_card_le {k : ℕ} {ι : Type*}
    (F : Finset ι) (B : ι → SourceLogBox (k + 1)) (S : Finset (Fin (k + 1)))
    (hSnonempty : S.Nonempty) (hSproper : S ≠ Finset.univ)
    (δ : ℝ) (hδ : 0 ≤ δ) (hwidth : ∀ j ∈ F, (B j).WidthLe δ)
    (X : Finset (Fin k → ℕ)) (P : (Fin k → ℕ) → Finset ℕ) (N M : ℕ)
    (hprime : ∀ x ∈ X, ∀ i, (x i).Prime)
    (hprod : ∀ x ∈ X, (∏ i, x i) ≤ M) :
    ((sourceSubsetFaceCrossingTuples F B S N X P).card : ℝ) ≤
      (k.factorial : ℝ) * (sourceSubsetFaceBandCoefficient S δ * N *
        (1 + Real.log (M : ℝ)) + M) := by
  simpa only [sourceSubsetFaceCrossingTuples, Finset.card_sigma, Nat.cast_sum] using
    sourceSubsetFace_crossing_mass_le F B S hSnonempty hSproper δ hδ hwidth X P N M hprime hprod

def sourceSubsetFaceCrossingFullTuples {k : ℕ} {ι : Type*}
    (F : Finset ι) (B : ι → SourceLogBox (k + 1)) (S : Finset (Fin (k + 1)))
    (N : ℕ) (X : Finset (Fin k → ℕ)) (P : (Fin k → ℕ) → Finset ℕ) :
    Finset (Fin (k + 1) → ℕ) :=
  (sourceSubsetFaceCrossingTuples F B S N X P).image (fun z => Fin.snoc z.1 z.2)

theorem sourceSubsetFace_crossing_full_tuples_properties {k : ℕ} {ι : Type*}
    (F : Finset ι) (B : ι → SourceLogBox (k + 1)) (S : Finset (Fin (k + 1)))
    (N : ℕ) (X : Finset (Fin k → ℕ)) (P : (Fin k → ℕ) → Finset ℕ)
    (p : Fin (k + 1) → ℕ) (hp : p ∈ sourceSubsetFaceCrossingFullTuples F B S N X P) :
    (∀ i, (p i).Prime) ∧ (∏ i, p i) ≤ N ∧ sourceCrossingSubsetFacePoint F B S p := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
  have hzfiber := (Finset.mem_sigma.mp hz).2
  obtain ⟨_, hprod, hpoint⟩ := Finset.mem_filter.mp hzfiber
  refine ⟨hpoint.1, ?_, hpoint⟩
  simpa only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] using hprod

/-- A finite set of actual full prime tuples in the union of all crossing
boxes. Repeated membership in boxes has already disappeared in this set. -/
theorem sourceSubsetFace_crossing_full_tuples_card_le {k : ℕ} {ι : Type*}
    (F : Finset ι) (B : ι → SourceLogBox (k + 1)) (S : Finset (Fin (k + 1)))
    (hSnonempty : S.Nonempty) (hSproper : S ≠ Finset.univ)
    (δ : ℝ) (hδ : 0 ≤ δ) (hwidth : ∀ j ∈ F, (B j).WidthLe δ)
    (X : Finset (Fin k → ℕ)) (P : (Fin k → ℕ) → Finset ℕ) (N M : ℕ)
    (hprime : ∀ x ∈ X, ∀ i, (x i).Prime)
    (hprod : ∀ x ∈ X, (∏ i, x i) ≤ M) :
    ((sourceSubsetFaceCrossingFullTuples F B S N X P).card : ℝ) ≤
      (k.factorial : ℝ) * (sourceSubsetFaceBandCoefficient S δ * N *
        (1 + Real.log (M : ℝ)) + M) := by
  have hcard : (sourceSubsetFaceCrossingFullTuples F B S N X P).card ≤
      (sourceSubsetFaceCrossingTuples F B S N X P).card := Finset.card_image_le
  exact (show ((sourceSubsetFaceCrossingFullTuples F B S N X P).card : ℝ) ≤
      ((sourceSubsetFaceCrossingTuples F B S N X P).card : ℝ) by exact_mod_cast hcard).trans
    (sourceSubsetFace_crossing_tuples_card_le F B S hSnonempty hSproper δ hδ hwidth
      X P N M hprime hprod)

/-- The raw geometric count, with its actual exponential modulus paid
linearly for all widths below the explicit positive fixed threshold. -/
theorem sourceSubsetFace_crossing_full_tuples_linear_le {k : ℕ} {ι : Type*}
    (F : Finset ι) (B : ι → SourceLogBox (k + 1)) (S : Finset (Fin (k + 1)))
    (hSnonempty : S.Nonempty) (hSproper : S ≠ Finset.univ)
    (δ : ℝ) (hδ : 0 ≤ δ) (hsmall : δ ≤ sourceSubsetFaceSmallWidth S)
    (hwidth : ∀ j ∈ F, (B j).WidthLe δ)
    (X : Finset (Fin k → ℕ)) (P : (Fin k → ℕ) → Finset ℕ) (N M : ℕ)
    (hMN : M ≤ N) (hlog : 1 ≤ Real.log (N : ℝ))
    (hprime : ∀ x ∈ X, ∀ i, (x i).Prime)
    (hprod : ∀ x ∈ X, (∏ i, x i) ≤ M) :
    ((sourceSubsetFaceCrossingFullTuples F B S N X P).card : ℝ) ≤
      sourceSubsetFaceEnvelopeConstant S * (δ * N * Real.log N + M) := by
  have hraw := sourceSubsetFace_crossing_full_tuples_card_le
    F B S hSnonempty hSproper δ hδ hwidth X P N M hprime hprod
  have hlogM : Real.log (M : ℝ) ≤ Real.log (N : ℝ) := by
    by_cases hM : M = 0
    · simp only [hM, Nat.cast_zero, Real.log_zero]
      linarith
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hM) (by exact_mod_cast hMN)
  have hlogM' : 1 + Real.log (M : ℝ) ≤ 2 * Real.log N := by linarith
  have ha := sourceSubsetFaceBandCoefficient_nonneg S δ hδ
  have hlinear := sourceSubsetFaceLinearConstant_nonneg S
  have hcoeff := sourceSubsetFaceBandCoefficient_le_linear S δ hδ hsmall
  have hδNL : 0 ≤ δ * (N : ℝ) * Real.log N := by positivity
  have hNlog : 0 ≤ (N : ℝ) * Real.log N := by positivity
  have hcoeffPaid := mul_le_mul_of_nonneg_right hcoeff hNlog
  refine hraw.trans ?_
  calc
    _ ≤ (k.factorial : ℝ) *
        (sourceSubsetFaceBandCoefficient S δ * N * (2 * Real.log N) + M) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact add_le_add (mul_le_mul_of_nonneg_left hlogM' (by positivity)) le_rfl
    _ ≤ 2 * (k.factorial : ℝ) *
        (sourceSubsetFaceBandCoefficient S δ * N * Real.log N + M) := by
      have hpaid := mul_nonneg (Nat.cast_nonneg k.factorial : (0 : ℝ) ≤ k.factorial)
        (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
      nlinarith only [hpaid]
    _ ≤ 2 * (k.factorial : ℝ) *
        (sourceSubsetFaceLinearConstant S * (δ * N * Real.log N) + M) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add _ le_rfl
      nlinarith only [hcoeffPaid]
    _ ≤ 2 * (k.factorial : ℝ) *
        ((sourceSubsetFaceLinearConstant S + 1) * (δ * N * Real.log N + M)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_nonneg hlinear (Nat.cast_nonneg M)]
    _ = _ := by unfold sourceSubsetFaceEnvelopeConstant; ring

/-- Moving logarithmic meshes and the missing-axis power saving give any
fixed logarithmic precision for this one actual face, uniformly in all
finite box families. This is an ordinary count, with no AP/BV input. -/
theorem sourceSubsetFace_crossing_full_tuples_log_precision {k : ℕ} {ι : Type*}
    (S : Finset (Fin (k + 1))) (hSnonempty : S.Nonempty) (hSproper : S ≠ Finset.univ)
    (σ : ℝ) (hσ : 0 < σ) (p D : ℕ) (hD : p + 1 ≤ D) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (F : Finset ι) (B : ι → SourceLogBox (k + 1)),
      ∀ (X : Finset (Fin k → ℕ)) (P : (Fin k → ℕ) → Finset ℕ) (M : ℕ),
      (∀ j ∈ F, (B j).WidthLe (1 / (Real.log N)^D)) →
      (∀ x ∈ X, ∀ i, (x i).Prime) → (∀ x ∈ X, (∏ i, x i) ≤ M) →
      (M : ℝ) ≤ (N : ℝ)^(1 - σ) →
      ((sourceSubsetFaceCrossingFullTuples F B S N X P).card : ℝ) ≤
        2 * sourceSubsetFaceEnvelopeConstant S * N / (Real.log N)^p := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrate := sourceSubsetFaceRate_nonneg S
  have hden : 0 < 1 + sourceSubsetFaceRate S := by linarith
  filter_upwards [hlog.eventually_ge_atTop (max 1 (1 + sourceSubsetFaceRate S)),
    eventually_ge_atTop (1 : ℕ), sourceBV_power_saving_log_precision σ hσ 0 p]
    with N hL hN hsave
  intro F B X P M hwidth hprime hprod hM
  have hL1 : 1 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hL
  have hLp : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hL1
  have hLrate : 1 + sourceSubsetFaceRate S ≤ Real.log (N : ℝ) :=
    (le_max_right _ _).trans hL
  have hDpos : D ≠ 0 := by omega
  have hdenpow : 1 + sourceSubsetFaceRate S ≤ (Real.log N)^D :=
    hLrate.trans (le_self_pow₀ hL1 hDpos)
  have hsmall : 1 / (Real.log N)^D ≤ sourceSubsetFaceSmallWidth S :=
    one_div_le_one_div_of_le hden hdenpow
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpowN : (N : ℝ)^(1 - σ) ≤ (N : ℝ) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hNr (by linarith : 1 - σ ≤ (1 : ℝ)))
  have hMN : M ≤ N := by exact_mod_cast hM.trans hpowN
  have hfinite := sourceSubsetFace_crossing_full_tuples_linear_le F B S hSnonempty hSproper
    (1 / (Real.log N)^D) (by positivity) hsmall hwidth X P N M hMN hL1 hprime hprod
  have hmain : (1 / (Real.log N)^D) * (N : ℝ) * Real.log N ≤ N / (Real.log N)^p := by
    calc
      _ = (N : ℝ) * (Real.log N)^1 / (Real.log N)^D := by ring
      _ ≤ _ := sourceBV_log_quotient_precision N D p 1 hL1 hD
  have hsave' : (M : ℝ) ≤ N / (Real.log N)^p := by
    exact hM.trans (by simpa only [pow_zero, mul_one] using hsave)
  refine hfinite.trans ?_
  calc
    _ ≤ sourceSubsetFaceEnvelopeConstant S *
        (N / (Real.log N)^p + N / (Real.log N)^p) :=
      mul_le_mul_of_nonneg_left (add_le_add hmain hsave') (sourceSubsetFaceEnvelopeConstant_pos S).le
    _ = _ := by ring

end GoldbachChowla
