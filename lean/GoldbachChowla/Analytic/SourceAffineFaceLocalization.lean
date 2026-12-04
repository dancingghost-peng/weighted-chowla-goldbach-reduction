import GoldbachChowla.Analytic.SourceLogFaceLocalization

/-! Physical logarithmic faces with an arbitrary nonzero pivot axis.
The pivot is swapped with the last coordinate before integer counting.
Thus sorting faces as well as subset faces use the same actual union
envelope, with constructed endpoints and no box-family cardinality cost. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open Filter

namespace GoldbachChowla

def sourceAffineFaceForm {r : ℕ} (c : Fin r → ℝ) (z : Fin r → ℝ) : ℝ :=
  ∑ i, c i * z i

def sourceAffineFaceL1 {r : ℕ} (c : Fin r → ℝ) : ℝ := ∑ i, |c i|

theorem sourceAffineFaceL1_nonneg {r : ℕ} (c : Fin r → ℝ) :
    0 ≤ sourceAffineFaceL1 c := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem sourceAffineFace_exists_pivot {r : ℕ} (c : Fin r → ℝ) (hc : c ≠ 0) :
    ∃ j, c j ≠ 0 := by
  by_contra h
  push_neg at h
  apply hc
  funext j
  exact h j

def sourceAffinePivotSwap {k : ℕ} (j : Fin (k + 1)) : Equiv.Perm (Fin (k + 1)) :=
  Equiv.swap j (Fin.last k)

def sourceAffineFaceTuple {k : ℕ} (j : Fin (k + 1))
    (x : Fin k → ℕ) (p : ℕ) (i : Fin (k + 1)) : ℕ :=
  (Fin.snoc x p : Fin (k + 1) → ℕ) (sourceAffinePivotSwap j i)

theorem sourceAffineFaceTuple_pivot {k : ℕ} (j : Fin (k + 1)) (x : Fin k → ℕ) (p : ℕ) :
    sourceAffineFaceTuple j x p j = p := by
  simp only [sourceAffineFaceTuple, sourceAffinePivotSwap, Equiv.swap_apply_left, Fin.snoc_last]

theorem sourceAffineFaceTuple_product {k : ℕ} (j : Fin (k + 1)) (x : Fin k → ℕ) (p : ℕ) :
    (∏ i, sourceAffineFaceTuple j x p i) = (∏ i, x i) * p := by
  have h := Equiv.prod_comp (sourceAffinePivotSwap j) (Fin.snoc x p : Fin (k + 1) → ℕ)
  simpa only [sourceAffineFaceTuple, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] using h

def sourceAffineFaceOthers {k : ℕ} (j : Fin (k + 1)) (p : Fin (k + 1) → ℕ)
    (i : Fin k) : ℕ := p (sourceAffinePivotSwap j i.castSucc)

theorem sourceAffineFaceTuple_decompose {k : ℕ} (j : Fin (k + 1)) (p : Fin (k + 1) → ℕ) :
    sourceAffineFaceTuple j (sourceAffineFaceOthers j p) (p j) = p := by
  have hsnoc : (Fin.snoc (sourceAffineFaceOthers j p) (p j) : Fin (k + 1) → ℕ) =
      fun i => p (sourceAffinePivotSwap j i) := by
    funext i
    refine Fin.lastCases ?_ (fun t => ?_) i
    · simp only [Fin.snoc_last, sourceAffinePivotSwap, Equiv.swap_apply_right]
    · simp only [Fin.snoc_castSucc, sourceAffineFaceOthers]
  funext i
  simp only [sourceAffineFaceTuple, hsnoc, sourceAffinePivotSwap, Equiv.swap_apply_self]

theorem sourceAffineFaceOthers_prime {k : ℕ} (j : Fin (k + 1)) (p : Fin (k + 1) → ℕ)
    (hp : ∀ i, (p i).Prime) : ∀ i, (sourceAffineFaceOthers j p i).Prime :=
  fun i => hp _

def sourceAffineFaceTail {k : ℕ} (c : Fin (k + 1) → ℝ) (j : Fin (k + 1))
    (x : Fin k → ℕ) : ℝ :=
  ∑ i, c (sourceAffinePivotSwap j i.castSucc) * Real.log (x i : ℝ)

theorem sourceAffineFaceForm_tuple {k : ℕ} (c : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) (x : Fin k → ℕ) (p : ℕ) :
    sourceAffineFaceForm c (fun i => Real.log (sourceAffineFaceTuple j x p i : ℝ)) =
      sourceAffineFaceTail c j x + c j * Real.log (p : ℝ) := by
  have hsum := Equiv.sum_comp (sourceAffinePivotSwap j)
    (fun i => c i * Real.log (sourceAffineFaceTuple j x p i : ℝ))
  have hcanonical : sourceAffineFaceForm c
      (fun i => Real.log (sourceAffineFaceTuple j x p i : ℝ)) =
      ∑ i, c (sourceAffinePivotSwap j i) *
        Real.log (((Fin.snoc x p : Fin (k + 1) → ℕ) i : ℕ) : ℝ) := by
    simpa only [sourceAffineFaceForm, sourceAffineFaceTuple, sourceAffinePivotSwap,
      Equiv.swap_apply_self] using hsum.symm
  rw [hcanonical, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, sourceAffineFaceTail,
    sourceAffinePivotSwap, Equiv.swap_apply_right]

def SourceLogBox.CrossesAffineFace {r : ℕ} (B : SourceLogBox r) (c : Fin r → ℝ) : Prop :=
  ∃ zLo zHi : Fin r → ℝ, B.Contains zLo ∧ B.Contains zHi ∧
    sourceAffineFaceForm c zLo ≤ 0 ∧ 0 ≤ sourceAffineFaceForm c zHi

def sourceCrossingAffineFacePoint {r : ℕ} {ι : Type*}
    (F : Finset ι) (B : ι → SourceLogBox r) (c : Fin r → ℝ) (p : Fin r → ℕ) : Prop :=
  (∀ i, (p i).Prime) ∧ ∃ b ∈ F,
    (B b).Contains (fun i => Real.log (p i : ℝ)) ∧ (B b).CrossesAffineFace c

theorem sourceAffineFaceForm_lipschitz {r : ℕ} (c : Fin r → ℝ)
    (z w : Fin r → ℝ) (δ : ℝ) (hzw : ∀ i, |z i - w i| ≤ δ) :
    |sourceAffineFaceForm c z - sourceAffineFaceForm c w| ≤ sourceAffineFaceL1 c * δ := by
  have hid : sourceAffineFaceForm c z - sourceAffineFaceForm c w =
      ∑ i, c i * (z i - w i) := by
    simp only [sourceAffineFaceForm, mul_sub, Finset.sum_sub_distrib]
  rw [hid]
  calc
    _ ≤ ∑ i, |c i * (z i - w i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |c i| * δ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hzw i) (abs_nonneg _)
    _ = sourceAffineFaceL1 c * δ := by rw [sourceAffineFaceL1, Finset.sum_mul]

theorem sourceLogBox_crossing_affine_face_strip {r : ℕ}
    (B : SourceLogBox r) (c : Fin r → ℝ) (δ : ℝ)
    (hwidth : B.WidthLe δ) (hcross : B.CrossesAffineFace c)
    (z : Fin r → ℝ) (hz : B.Contains z) :
    |sourceAffineFaceForm c z| ≤ sourceAffineFaceL1 c * δ := by
  obtain ⟨zLo, zHi, hzLo, hzHi, hlo, hhi⟩ := hcross
  have hLoDist := abs_le.mp (sourceAffineFaceForm_lipschitz c z zLo δ
    (sourceLogBox_abs_coordinate_sub_le B δ hwidth z zLo hz hzLo))
  have hHiDist := abs_le.mp (sourceAffineFaceForm_lipschitz c z zHi δ
    (sourceLogBox_abs_coordinate_sub_le B δ hwidth z zHi hz hzHi))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem sourceCrossingAffineFacePoint_strip {r : ℕ} {ι : Type*}
    (F : Finset ι) (B : ι → SourceLogBox r) (c : Fin r → ℝ) (δ : ℝ)
    (hwidth : ∀ b ∈ F, (B b).WidthLe δ) (p : Fin r → ℕ)
    (hp : sourceCrossingAffineFacePoint F B c p) :
    |sourceAffineFaceForm c (fun i => Real.log (p i : ℝ))| ≤ sourceAffineFaceL1 c * δ := by
  obtain ⟨_, b, hb, hpB, hcross⟩ := hp
  exact sourceLogBox_crossing_affine_face_strip (B b) c δ (hwidth b hb) hcross _ hpB

def sourceAffineFaceCenter {k : ℕ} (c : Fin (k + 1) → ℝ) (j : Fin (k + 1))
    (x : Fin k → ℕ) : ℝ := -sourceAffineFaceTail c j x / c j

def sourceAffineFaceRadius {k : ℕ} (c : Fin (k + 1) → ℝ) (j : Fin (k + 1)) (δ : ℝ) : ℝ :=
  sourceAffineFaceL1 c * δ / |c j|

def sourceAffineFaceBandCoefficient {k : ℕ} (c : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) (δ : ℝ) : ℝ := Real.exp (2 * sourceAffineFaceRadius c j δ) - 1

def sourceAffineFaceRate {k : ℕ} (c : Fin (k + 1) → ℝ) (j : Fin (k + 1)) : ℝ :=
  2 * sourceAffineFaceL1 c / |c j|

def sourceAffineFaceSmallWidth {k : ℕ} (c : Fin (k + 1) → ℝ) (j : Fin (k + 1)) : ℝ :=
  1 / (1 + sourceAffineFaceRate c j)

def sourceAffineFaceLinearConstant {k : ℕ} (c : Fin (k + 1) → ℝ) (j : Fin (k + 1)) : ℝ :=
  (Real.exp 1 - 1) * sourceAffineFaceRate c j

def sourceAffineFaceEnvelopeConstant {k : ℕ} (c : Fin (k + 1) → ℝ) (j : Fin (k + 1)) : ℝ :=
  2 * (k.factorial : ℝ) * (sourceAffineFaceLinearConstant c j + 1)

def sourceAffineFaceLower {k : ℕ} (N : ℕ) (c : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) (δ : ℝ) (x : Fin k → ℕ) : ℝ :=
  min ((N : ℝ) / ((∏ i, x i : ℕ) : ℝ))
    (Real.exp (sourceAffineFaceCenter c j x - sourceAffineFaceRadius c j δ))

def sourceAffineFaceUpper {k : ℕ} (N : ℕ) (c : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) (δ : ℝ) (x : Fin k → ℕ) : ℝ :=
  min ((N : ℝ) / ((∏ i, x i : ℕ) : ℝ))
    (Real.exp (sourceAffineFaceCenter c j x + sourceAffineFaceRadius c j δ))

theorem sourceAffineFaceRadius_nonneg {k : ℕ} (c : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) (δ : ℝ) (hδ : 0 ≤ δ) :
    0 ≤ sourceAffineFaceRadius c j δ :=
  div_nonneg (mul_nonneg (sourceAffineFaceL1_nonneg c) hδ) (abs_nonneg _)

theorem sourceAffineFaceBandCoefficient_nonneg {k : ℕ} (c : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) (δ : ℝ) (hδ : 0 ≤ δ) :
    0 ≤ sourceAffineFaceBandCoefficient c j δ := by
  have h := Real.exp_le_exp.mpr (show 0 ≤ 2 * sourceAffineFaceRadius c j δ by
    exact mul_nonneg (by norm_num) (sourceAffineFaceRadius_nonneg c j δ hδ))
  simpa only [Real.exp_zero, sourceAffineFaceBandCoefficient, sub_nonneg] using h

theorem sourceAffineFaceRate_nonneg {k : ℕ} (c : Fin (k + 1) → ℝ) (j : Fin (k + 1)) :
    0 ≤ sourceAffineFaceRate c j :=
  div_nonneg (mul_nonneg (by norm_num) (sourceAffineFaceL1_nonneg c)) (abs_nonneg _)

theorem sourceAffineFaceSmallWidth_pos {k : ℕ} (c : Fin (k + 1) → ℝ) (j : Fin (k + 1)) :
    0 < sourceAffineFaceSmallWidth c j := by
  unfold sourceAffineFaceSmallWidth
  have hrate := sourceAffineFaceRate_nonneg c j
  positivity

theorem sourceAffineFaceLinearConstant_nonneg {k : ℕ} (c : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) : 0 ≤ sourceAffineFaceLinearConstant c j := by
  have he : 1 ≤ Real.exp (1 : ℝ) := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (by norm_num : (0 : ℝ) ≤ 1)
  exact mul_nonneg (sub_nonneg.mpr he) (sourceAffineFaceRate_nonneg c j)

theorem sourceAffineFaceEnvelopeConstant_pos {k : ℕ} (c : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) : 0 < sourceAffineFaceEnvelopeConstant c j := by
  unfold sourceAffineFaceEnvelopeConstant
  have hlinear := sourceAffineFaceLinearConstant_nonneg c j
  have hfact : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  positivity

theorem sourceAffineFaceBandCoefficient_le_linear {k : ℕ} (c : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) (δ : ℝ) (hδ : 0 ≤ δ) (hsmall : δ ≤ sourceAffineFaceSmallWidth c j) :
    sourceAffineFaceBandCoefficient c j δ ≤ sourceAffineFaceLinearConstant c j * δ := by
  have hrate := sourceAffineFaceRate_nonneg c j
  have hden : 0 < 1 + sourceAffineFaceRate c j := by linarith
  have hsmall' : δ * (1 + sourceAffineFaceRate c j) ≤ 1 := (le_div_iff₀ hden).mp hsmall
  have harg0 : 0 ≤ sourceAffineFaceRate c j * δ := mul_nonneg hrate hδ
  have harg1 : sourceAffineFaceRate c j * δ ≤ 1 := by nlinarith
  have hid : 2 * sourceAffineFaceRadius c j δ = sourceAffineFaceRate c j * δ := by
    unfold sourceAffineFaceRadius sourceAffineFaceRate
    ring
  unfold sourceAffineFaceBandCoefficient
  rw [hid]
  exact (sourceExp_sub_one_le_unit_linear _ harg0 harg1).trans_eq (by
    unfold sourceAffineFaceLinearConstant
    ring)

theorem sourceAffineFace_band_order {k : ℕ} (N : ℕ) (c : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) (δ : ℝ) (hδ : 0 ≤ δ) (x : Fin k → ℕ) :
    sourceAffineFaceLower N c j δ x ≤ sourceAffineFaceUpper N c j δ x := by
  unfold sourceAffineFaceLower sourceAffineFaceUpper
  apply min_le_min le_rfl
  apply Real.exp_le_exp.mpr
  have hr := sourceAffineFaceRadius_nonneg c j δ hδ
  linarith

theorem sourceAffineFace_band_width {k : ℕ} (N : ℕ) (c : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) (δ : ℝ) (hδ : 0 ≤ δ) (x : Fin k → ℕ) :
    sourceAffineFaceUpper N c j δ x - sourceAffineFaceLower N c j δ x ≤
      sourceAffineFaceBandCoefficient c j δ * N / ((∏ i, x i : ℕ) : ℝ) := by
  have h := sourceMin_exp_band_width ((N : ℝ) / ((∏ i, x i : ℕ) : ℝ))
    (sourceAffineFaceCenter c j x) (sourceAffineFaceRadius c j δ) (by positivity)
    (sourceAffineFaceRadius_nonneg c j δ hδ)
  simpa only [sourceAffineFaceLower, sourceAffineFaceUpper, sourceAffineFaceBandCoefficient,
    div_eq_mul_inv, mul_assoc] using h

def sourceAffineFaceCrossingFiber {k : ℕ} {ι : Type*}
    (F : Finset ι) (B : ι → SourceLogBox (k + 1)) (c : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) (N : ℕ) (P : (Fin k → ℕ) → Finset ℕ) (x : Fin k → ℕ) : Finset ℕ :=
  (P x).filter fun p => (∏ i, x i) * p ≤ N ∧
    sourceCrossingAffineFacePoint F B c (sourceAffineFaceTuple j x p)

theorem sourceAffineFace_crossing_fiber_band {k : ℕ} {ι : Type*}
    (F : Finset ι) (B : ι → SourceLogBox (k + 1)) (c : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) (hcj : c j ≠ 0) (N : ℕ) (P : (Fin k → ℕ) → Finset ℕ) (δ : ℝ)
    (hwidth : ∀ b ∈ F, (B b).WidthLe δ) (x : Fin k → ℕ) (hprime : ∀ i, (x i).Prime)
    (p : ℕ) (hp : p ∈ sourceAffineFaceCrossingFiber F B c j N P x) :
    sourceAffineFaceLower N c j δ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ sourceAffineFaceUpper N c j δ x := by
  obtain ⟨_, hprod, hpoint⟩ := Finset.mem_filter.mp hp
  have hpprime : p.Prime := by simpa only [sourceAffineFaceTuple_pivot] using hpoint.1 j
  have hnear := sourceCrossingAffineFacePoint_strip F B c δ hwidth _ hpoint
  rw [sourceAffineFaceForm_tuple] at hnear
  have hinterval := sourceLogFace_exp_interval (c j) (sourceAffineFaceTail c j x)
    (sourceAffineFaceL1 c * δ) hcj p hpprime.pos hnear
  have hprodpos : (0 : ℝ) < ((∏ i, x i : ℕ) : ℝ) := by
    exact_mod_cast sourcePrimeTuple_product_pos x hprime
  have hpCap : (p : ℝ) ≤ (N : ℝ) / ((∏ i, x i : ℕ) : ℝ) := by
    apply (le_div_iff₀ hprodpos).mpr
    have hprodreal : ((∏ i, x i : ℕ) : ℝ) * (p : ℝ) ≤ N := by exact_mod_cast hprod
    nlinarith
  exact ⟨(min_le_right _ _).trans hinterval.1, le_min hpCap hinterval.2⟩

def sourceAffineFaceCrossingFullTuples {k : ℕ} {ι : Type*}
    (F : Finset ι) (B : ι → SourceLogBox (k + 1)) (c : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) (N : ℕ) (X : Finset (Fin k → ℕ))
    (P : (Fin k → ℕ) → Finset ℕ) : Finset (Fin (k + 1) → ℕ) :=
  (X.sigma (sourceAffineFaceCrossingFiber F B c j N P)).image
    (fun z => sourceAffineFaceTuple j z.1 z.2)

theorem sourceAffineFace_mem_full_of_point {k : ℕ} {ι : Type*}
    (F : Finset ι) (B : ι → SourceLogBox (k + 1)) (c : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) (N : ℕ) (X : Finset (Fin k → ℕ)) (P : (Fin k → ℕ) → Finset ℕ)
    (p : Fin (k + 1) → ℕ) (hpoint : sourceCrossingAffineFacePoint F B c p)
    (hprod : (∏ i, p i) ≤ N) (hX : sourceAffineFaceOthers j p ∈ X)
    (hP : p j ∈ P (sourceAffineFaceOthers j p)) :
    p ∈ sourceAffineFaceCrossingFullTuples F B c j N X P := by
  have hmul : (∏ i, sourceAffineFaceOthers j p i) * p j = ∏ i, p i := by
    rw [← sourceAffineFaceTuple_product j (sourceAffineFaceOthers j p) (p j),
      sourceAffineFaceTuple_decompose]
  apply Finset.mem_image.mpr
  refine ⟨⟨sourceAffineFaceOthers j p, p j⟩, Finset.mem_sigma.mpr ⟨hX, ?_⟩,
    sourceAffineFaceTuple_decompose j p⟩
  apply Finset.mem_filter.mpr
  exact ⟨hP, by rw [hmul]; exact hprod, by rwa [sourceAffineFaceTuple_decompose]⟩

theorem sourceAffineFace_crossing_full_tuples_properties {k : ℕ} {ι : Type*}
    (F : Finset ι) (B : ι → SourceLogBox (k + 1)) (c : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) (N : ℕ) (X : Finset (Fin k → ℕ)) (P : (Fin k → ℕ) → Finset ℕ)
    (p : Fin (k + 1) → ℕ) (hp : p ∈ sourceAffineFaceCrossingFullTuples F B c j N X P) :
    (∀ i, (p i).Prime) ∧ (∏ i, p i) ≤ N ∧ sourceCrossingAffineFacePoint F B c p := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨_, hprod, hpoint⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp hz).2
  exact ⟨hpoint.1, by simpa only [sourceAffineFaceTuple_product] using hprod, hpoint⟩

theorem sourceAffineFace_crossing_full_tuples_card_le {k : ℕ} {ι : Type*}
    (F : Finset ι) (B : ι → SourceLogBox (k + 1)) (c : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) (hcj : c j ≠ 0) (δ : ℝ) (hδ : 0 ≤ δ)
    (hwidth : ∀ b ∈ F, (B b).WidthLe δ)
    (X : Finset (Fin k → ℕ)) (P : (Fin k → ℕ) → Finset ℕ) (N M : ℕ)
    (hprime : ∀ x ∈ X, ∀ i, (x i).Prime) (hprod : ∀ x ∈ X, (∏ i, x i) ≤ M) :
    ((sourceAffineFaceCrossingFullTuples F B c j N X P).card : ℝ) ≤
      (k.factorial : ℝ) * (sourceAffineFaceBandCoefficient c j δ * N *
        (1 + Real.log (M : ℝ)) + M) := by
  have hmass := sourcePrimeTuples_located_axis_mass_le X
    (sourceAffineFaceCrossingFiber F B c j N P) N M (sourceAffineFaceBandCoefficient c j δ)
    (sourceAffineFaceBandCoefficient_nonneg c j δ hδ)
    (sourceAffineFaceLower N c j δ) (sourceAffineFaceUpper N c j δ) hprime hprod
    (fun x _ => sourceAffineFace_band_order N c j δ hδ x)
    (fun x hx p hp => sourceAffineFace_crossing_fiber_band F B c j hcj N P δ hwidth x (hprime x hx) p hp)
    (fun x _ => sourceAffineFace_band_width N c j δ hδ x)
  have hcard : (sourceAffineFaceCrossingFullTuples F B c j N X P).card ≤
      (X.sigma (sourceAffineFaceCrossingFiber F B c j N P)).card := Finset.card_image_le
  have hcard' : ((sourceAffineFaceCrossingFullTuples F B c j N X P).card : ℝ) ≤
      ∑ x ∈ X, ((sourceAffineFaceCrossingFiber F B c j N P x).card : ℝ) := by
    have hcast : ((sourceAffineFaceCrossingFullTuples F B c j N X P).card : ℝ) ≤
        ((X.sigma (sourceAffineFaceCrossingFiber F B c j N P)).card : ℝ) := by
      exact_mod_cast hcard
    simpa only [Finset.card_sigma, Nat.cast_sum] using hcast
  exact hcard'.trans hmass

theorem sourceAffineFace_crossing_full_tuples_linear_le {k : ℕ} {ι : Type*}
    (F : Finset ι) (B : ι → SourceLogBox (k + 1)) (c : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) (hcj : c j ≠ 0) (δ : ℝ) (hδ : 0 ≤ δ)
    (hsmall : δ ≤ sourceAffineFaceSmallWidth c j) (hwidth : ∀ b ∈ F, (B b).WidthLe δ)
    (X : Finset (Fin k → ℕ)) (P : (Fin k → ℕ) → Finset ℕ) (N M : ℕ)
    (hMN : M ≤ N) (hlog : 1 ≤ Real.log (N : ℝ))
    (hprime : ∀ x ∈ X, ∀ i, (x i).Prime) (hprod : ∀ x ∈ X, (∏ i, x i) ≤ M) :
    ((sourceAffineFaceCrossingFullTuples F B c j N X P).card : ℝ) ≤
      sourceAffineFaceEnvelopeConstant c j * (δ * N * Real.log N + M) := by
  have hraw := sourceAffineFace_crossing_full_tuples_card_le F B c j hcj δ hδ hwidth X P N M hprime hprod
  have hlogM : Real.log (M : ℝ) ≤ Real.log (N : ℝ) := by
    by_cases hM : M = 0
    · simp only [hM, Nat.cast_zero, Real.log_zero]
      linarith
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hM) (by exact_mod_cast hMN)
  have hlogM' : 1 + Real.log (M : ℝ) ≤ 2 * Real.log N := by linarith
  have ha := sourceAffineFaceBandCoefficient_nonneg c j δ hδ
  have hlinear := sourceAffineFaceLinearConstant_nonneg c j
  have hcoeff := sourceAffineFaceBandCoefficient_le_linear c j δ hδ hsmall
  have hδNL : 0 ≤ δ * (N : ℝ) * Real.log N := by positivity
  have hNlog : 0 ≤ (N : ℝ) * Real.log N := by positivity
  have hcoeffPaid := mul_le_mul_of_nonneg_right hcoeff hNlog
  refine hraw.trans ?_
  calc
    _ ≤ (k.factorial : ℝ) *
        (sourceAffineFaceBandCoefficient c j δ * N * (2 * Real.log N) + M) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact add_le_add (mul_le_mul_of_nonneg_left hlogM' (by positivity)) le_rfl
    _ ≤ 2 * (k.factorial : ℝ) *
        (sourceAffineFaceBandCoefficient c j δ * N * Real.log N + M) := by
      have hpaid := mul_nonneg (Nat.cast_nonneg k.factorial : (0 : ℝ) ≤ k.factorial)
        (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
      nlinarith only [hpaid]
    _ ≤ 2 * (k.factorial : ℝ) *
        (sourceAffineFaceLinearConstant c j * (δ * N * Real.log N) + M) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add _ le_rfl
      nlinarith only [hcoeffPaid]
    _ ≤ 2 * (k.factorial : ℝ) *
        ((sourceAffineFaceLinearConstant c j + 1) * (δ * N * Real.log N + M)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_nonneg hlinear (Nat.cast_nonneg M)]
    _ = _ := by unfold sourceAffineFaceEnvelopeConstant; ring

theorem sourceAffineFace_crossing_full_tuples_log_precision {k : ℕ} {ι : Type*}
    (c : Fin (k + 1) → ℝ) (j : Fin (k + 1)) (hcj : c j ≠ 0)
    (σ : ℝ) (hσ : 0 < σ) (p D : ℕ) (hD : p + 1 ≤ D) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (F : Finset ι) (B : ι → SourceLogBox (k + 1)),
      ∀ (X : Finset (Fin k → ℕ)) (P : (Fin k → ℕ) → Finset ℕ) (M : ℕ),
      (∀ b ∈ F, (B b).WidthLe (1 / (Real.log N)^D)) →
      (∀ x ∈ X, ∀ i, (x i).Prime) → (∀ x ∈ X, (∏ i, x i) ≤ M) →
      (M : ℝ) ≤ (N : ℝ)^(1 - σ) →
      ((sourceAffineFaceCrossingFullTuples F B c j N X P).card : ℝ) ≤
        2 * sourceAffineFaceEnvelopeConstant c j * N / (Real.log N)^p := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrate := sourceAffineFaceRate_nonneg c j
  have hden : 0 < 1 + sourceAffineFaceRate c j := by linarith
  filter_upwards [hlog.eventually_ge_atTop (max 1 (1 + sourceAffineFaceRate c j)),
    eventually_ge_atTop (1 : ℕ), sourceBV_power_saving_log_precision σ hσ 0 p]
    with N hL hN hsave
  intro F B X P M hwidth hprime hprod hM
  have hL1 : 1 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hL
  have hLp : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hL1
  have hLrate : 1 + sourceAffineFaceRate c j ≤ Real.log (N : ℝ) := (le_max_right _ _).trans hL
  have hDpos : D ≠ 0 := by omega
  have hdenpow : 1 + sourceAffineFaceRate c j ≤ (Real.log N)^D :=
    hLrate.trans (le_self_pow₀ hL1 hDpos)
  have hsmall : 1 / (Real.log N)^D ≤ sourceAffineFaceSmallWidth c j :=
    one_div_le_one_div_of_le hden hdenpow
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpowN : (N : ℝ)^(1 - σ) ≤ (N : ℝ) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hNr (by linarith : 1 - σ ≤ (1 : ℝ)))
  have hMN : M ≤ N := by exact_mod_cast hM.trans hpowN
  have hfinite := sourceAffineFace_crossing_full_tuples_linear_le F B c j hcj
    (1 / (Real.log N)^D) (by positivity) hsmall hwidth X P N M hMN hL1 hprime hprod
  have hmain : (1 / (Real.log N)^D) * (N : ℝ) * Real.log N ≤ N / (Real.log N)^p := by
    calc
      _ = (N : ℝ) * (Real.log N)^1 / (Real.log N)^D := by ring
      _ ≤ _ := sourceBV_log_quotient_precision N D p 1 hL1 hD
  have hsave' : (M : ℝ) ≤ N / (Real.log N)^p :=
    hM.trans (by simpa only [pow_zero, mul_one] using hsave)
  refine hfinite.trans ?_
  calc
    _ ≤ sourceAffineFaceEnvelopeConstant c j *
        (N / (Real.log N)^p + N / (Real.log N)^p) :=
      mul_le_mul_of_nonneg_left (add_le_add hmain hsave') (sourceAffineFaceEnvelopeConstant_pos c j).le
    _ = _ := by ring

/-- Sorting two physical coordinates is a face with a usable pivot even
when the last coefficient vanishes. -/
def sourceSortingFaceCoefficients {r : ℕ} (a b : Fin r) (i : Fin r) : ℝ :=
  (if i = a then 1 else 0) - (if i = b then 1 else 0)

theorem sourceSortingFaceCoefficients_pivot {r : ℕ} (a b : Fin r) (hab : a ≠ b) :
    sourceSortingFaceCoefficients a b a ≠ 0 := by
  simp only [sourceSortingFaceCoefficients, if_pos rfl, if_neg hab, sub_zero, ne_eq]
  norm_num

theorem sourceSortingFaceForm_eq {r : ℕ} (a b : Fin r) (z : Fin r → ℝ) :
    sourceAffineFaceForm (sourceSortingFaceCoefficients a b) z = z a - z b := by
  simp [sourceAffineFaceForm, sourceSortingFaceCoefficients, sub_mul, Finset.sum_sub_distrib, ite_mul]

end GoldbachChowla
