import GoldbachChowla.Certificate.CellGeometryFloor
import GoldbachChowla.Weight.PolyhedralDomainMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Actual half-open projection cubes: floor-cell uniqueness, disjointness,
projection volume, and finite integral decomposition. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open MeasureTheory Set

namespace GoldbachChowla.Certificate

/-- The free-coordinate cube in the manuscript.  The last normalized
coordinate is dependent and contributes no additional volume factor. -/
def halfOpenProjectionCell (n r : ℕ) (t : List ℕ) : Set (Fin r → ℝ) :=
  Set.univ.pi (fun i => Set.Ico ((t.getD i 0 : ℝ)/n) (((t.getD i 0 : ℝ)+1)/n))

theorem measurableSet_halfOpenProjectionCell (n r : ℕ) (t : List ℕ) :
    MeasurableSet (halfOpenProjectionCell n r t) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

theorem mem_halfOpenProjectionCell_iff (n : ℕ) (hn : 0 < n) (r : ℕ)
    (t : List ℕ) (x : Fin r → ℝ) :
    x ∈ halfOpenProjectionCell n r t ↔
      ∀ i : Fin r, (t.getD i 0 : ℝ) ≤ (n : ℝ)*x i ∧
        (n : ℝ)*x i < (t.getD i 0 : ℝ)+1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [halfOpenProjectionCell, Set.mem_univ_pi, Set.mem_Ico]
  apply forall_congr'
  intro i
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨by nlinarith [(div_le_iff₀ hnR).mp hl],
      by nlinarith [(lt_div_iff₀ hnR).mp hu]⟩
  · rintro ⟨hl, hu⟩
    exact ⟨(div_le_iff₀ hnR).mpr (by nlinarith),
      (lt_div_iff₀ hnR).mpr (by nlinarith)⟩

theorem floorPrefix_eq_of_mem_halfOpenProjectionCell (n : ℕ) (hn : 0 < n)
    (r : ℕ) (t : List ℕ) (ht : t.length = r) (x : Fin r → ℝ)
    (hx : x ∈ halfOpenProjectionCell n r t) :
    floorPrefix n (List.ofFn x) = t := by
  have hcoords := (mem_halfOpenProjectionCell_iff n hn r t x).mp hx
  apply List.ext_getElem (by simp [floorPrefix, ht])
  intro i hi hit
  have hir : i < r := by simpa [ht] using hit
  have h := hcoords ⟨i, hir⟩
  rw [List.getD_eq_getElem t 0 hit] at h
  have hfloor : ⌊(n : ℝ)*x ⟨i, hir⟩⌋₊ = t[i] :=
    (Nat.floor_eq_iff ((Nat.cast_nonneg t[i]).trans h.1)).mpr h
  simpa only [floorPrefix, List.getElem_map, List.getElem_ofFn] using hfloor

theorem mem_halfOpenProjectionCell_floorPrefix (n : ℕ) (hn : 0 < n)
    (r : ℕ) (x : Fin r → ℝ) (hx : ∀ i, 0 ≤ x i) :
    x ∈ halfOpenProjectionCell n r (floorPrefix n (List.ofFn x)) := by
  apply (mem_halfOpenProjectionCell_iff n hn r _ x).mpr
  intro i
  have hget : (floorPrefix n (List.ofFn x)).getD i 0 = ⌊(n : ℝ)*x i⌋₊ := by
    rw [List.getD_eq_getElem _ 0 (by simp [floorPrefix, i.isLt])]
    simp [floorPrefix]
  rw [hget]
  exact ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hx i)),
    Nat.lt_floor_add_one _⟩

theorem halfOpenProjectionCell_unique (n : ℕ) (hn : 0 < n) (r : ℕ)
    (t s : List ℕ) (ht : t.length = r) (hs : s.length = r) (x : Fin r → ℝ)
    (hxt : x ∈ halfOpenProjectionCell n r t) (hxs : x ∈ halfOpenProjectionCell n r s) :
    t = s :=
  (floorPrefix_eq_of_mem_halfOpenProjectionCell n hn r t ht x hxt).symm.trans
    (floorPrefix_eq_of_mem_halfOpenProjectionCell n hn r s hs x hxs)

theorem halfOpenProjectionCell_disjoint (n : ℕ) (hn : 0 < n) (r : ℕ)
    (t s : List ℕ) (ht : t.length = r) (hs : s.length = r) (hne : t ≠ s) :
    Disjoint (halfOpenProjectionCell n r t) (halfOpenProjectionCell n r s) := by
  apply Set.disjoint_left.mpr
  intro x hxt hxs
  exact hne (halfOpenProjectionCell_unique n hn r t s ht hs x hxt hxs)

theorem volume_halfOpenProjectionCell (n r : ℕ) (t : List ℕ) :
    volume (halfOpenProjectionCell n r t) = ENNReal.ofReal (1/(n : ℝ)) ^ r := by
  have hlen (i : Fin r) : (((t.getD i 0 : ℝ)+1)/n) - ((t.getD i 0 : ℝ)/n) =
      1/(n : ℝ) := by ring
  simp only [halfOpenProjectionCell, Real.volume_pi_Ico, hlen,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem volume_halfOpenProjectionCell_ne_top (n r : ℕ) (t : List ℕ) :
    volume (halfOpenProjectionCell n r t) ≠ ⊤ := by
  simp [volume_halfOpenProjectionCell]

theorem volume_halfOpenProjectionCell_toReal (n r : ℕ) (t : List ℕ) :
    (volume (halfOpenProjectionCell n r t)).toReal = 1/(n : ℝ)^r := by
  rw [volume_halfOpenProjectionCell, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity)]
  simp [div_pow]

theorem halfOpenProjectionCell_subset_projectionCube (n : ℕ) (hn : 0 < n)
    (r : ℕ) (t : List ℕ) (ht : t.length = r) (x : Fin r → ℝ)
    (hx : x ∈ halfOpenProjectionCell n r t) : ProjectionCube n t (List.ofFn x) := by
  have hcoords := (mem_halfOpenProjectionCell_iff n hn r t x).mp hx
  apply List.forall₂_of_length_eq_of_get (by simpa using ht)
  intro i hi hit
  have hir : i < r := by simpa using hit
  have h := hcoords ⟨i, hir⟩
  rw [List.getD_eq_getElem t 0 hi] at h
  simpa only [List.get_eq_getElem, List.getElem_ofFn] using ⟨h.1, h.2.le⟩

/-- Pointwise upper bounds on a cube integrate with exactly the projection
volume `(1/n)^r`. -/
theorem integral_halfOpenProjectionCell_le (n r : ℕ) (t : List ℕ)
    (f : (Fin r → ℝ) → ℝ) (hf : Integrable f) (B : ℝ)
    (hB : ∀ x ∈ halfOpenProjectionCell n r t, f x ≤ B) :
    (∫ x in halfOpenProjectionCell n r t, f x) ≤ B/(n : ℝ)^r := by
  have hconst : IntegrableOn (fun _ : Fin r → ℝ => B) (halfOpenProjectionCell n r t) :=
    integrableOn_const (volume_halfOpenProjectionCell_ne_top n r t)
  calc
    _ ≤ ∫ _ in halfOpenProjectionCell n r t, B :=
      setIntegral_mono_on hf.integrableOn hconst (measurableSet_halfOpenProjectionCell n r t) hB
    _ = B/(n : ℝ)^r := by
      rw [setIntegral_const]
      simp only [Measure.real, volume_halfOpenProjectionCell_toReal, smul_eq_mul]
      ring

/-- A finite family of actual half-open cells decomposes an integrable
function supported on that family, up to null sets. -/
theorem integral_eq_sum_halfOpenProjectionCells (n : ℕ) (hn : 0 < n) (r : ℕ)
    (parents : Finset (List ℕ)) (hlength : ∀ t ∈ parents, t.length = r)
    (f : (Fin r → ℝ) → ℝ) (hf : Integrable f)
    (hcover : ∀ᵐ x, f x ≠ 0 → ∃ t ∈ parents, x ∈ halfOpenProjectionCell n r t) :
    (∫ x, f x) = ∑ t ∈ parents, ∫ x in halfOpenProjectionCell n r t, f x := by
  have hzero : ∀ᵐ x, x ∉ ⋃ t ∈ parents, halfOpenProjectionCell n r t → f x = 0 := by
    filter_upwards [hcover] with x hx
    intro hout
    by_contra hne
    obtain ⟨t, ht, hxt⟩ := hx hne
    exact hout (Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨ht, hxt⟩⟩)
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hzero]
  apply integral_biUnion_finset
  · intro t _
    exact measurableSet_halfOpenProjectionCell n r t
  · intro t ht s hs hne
    exact halfOpenProjectionCell_disjoint n hn r t s (hlength t ht) (hlength s hs) hne
  · intro t _
    exact hf.integrableOn

theorem actualDensityLoss_eq_sum_halfOpenProjectionCells (n : ℕ) (hn : 0 < n) (r : ℕ)
    (parents : Finset (List ℕ)) (hlength : ∀ t ∈ parents, t.length = r)
    (hcover : ∀ᵐ x, actualLossIntegrand r x ≠ 0 →
      ∃ t ∈ parents, x ∈ halfOpenProjectionCell n r t) :
    actualDensityLoss r =
      ∑ t ∈ parents, ∫ x in halfOpenProjectionCell n r t, actualLossIntegrand r x :=
  integral_eq_sum_halfOpenProjectionCells n hn r parents hlength _
    (integrable_actualLossIntegrand r) hcover

end GoldbachChowla.Certificate
