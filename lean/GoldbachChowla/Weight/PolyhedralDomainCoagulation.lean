import GoldbachChowla.Weight.PolyhedralDomain
import Mathlib.Data.List.GetD
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

set_option autoImplicit false
noncomputable section
open Set Topology

namespace GoldbachChowla

/-- A grouping uses each indexed atom once, retaining repeated real values. -/
def IndexGrouping {m : ℕ} (S : List (List (Fin m))) : Prop :=
  (∀ I ∈ S, I ≠ []) ∧ S.flatten.Perm (List.finRange m)

/-- The first `k` ordered group sums; valid applications have `k ≤ S.length`. -/
def coagulationMap (k : ℕ) {m : ℕ} (S : List (List (Fin m)))
    (x : Fin m → ℝ) : Fin k → ℝ :=
  fun i => ((S.getD i []).map x).sum

private theorem continuous_index_sum {m : ℕ} (I : List (Fin m)) :
    Continuous (fun x : Fin m → ℝ => (I.map x).sum) := by
  induction I with
  | nil => simpa using (continuous_const : Continuous (fun _ : Fin m → ℝ => (0 : ℝ)))
  | cons i I ih =>
    simpa only [List.map_cons, List.sum_cons, Function.comp_def] using
      continuous_add.comp ((continuous_apply i).prodMk ih)

theorem continuous_coagulationMap (k : ℕ) {m : ℕ} (S : List (List (Fin m))) :
    Continuous (coagulationMap k S) :=
  continuous_pi (fun i => continuous_index_sum (S.getD i []))

theorem coagulationMap_ofFn {m k : ℕ} (S : List (List (Fin m)))
    (x : Fin m → ℝ) (hk : k ≤ S.length) :
    List.ofFn (coagulationMap k S x) =
      (S.map (fun I => (I.map x).sum)).take k := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hk]
  · intro i hi hi'
    have hsi : i < S.length := lt_of_lt_of_le (by simpa using hi) hk
    simp [coagulationMap, List.getElem?_eq_getElem hsi]

theorem indexGrouping_coagulation {m : ℕ} {S : List (List (Fin m))}
    (hS : IndexGrouping S) {x : Fin m → ℝ} (hx : AtomRegion (List.ofFn x)) :
    CoagulationRegion (S.map (fun I => (I.map x).sum)) := by
  apply (coagulationRegion_iff_groups _).mpr
  refine ⟨S.map (List.map x), ?_, ?_, ?_⟩
  · intro G hG
    rcases List.mem_map.mp hG with ⟨I, hI, rfl⟩
    intro hnil
    exact hS.1 I hI (List.map_eq_nil_iff.mp hnil)
  · have hp : (S.map (List.map x)).flatten.Perm (List.ofFn x) := by
      rw [← List.map_flatten, List.ofFn_eq_map]
      exact hS.2.map x
    exact (atomRegion_perm hp).mpr hx
  · simp only [List.map_map, Function.comp_def]

private theorem splitLengths_map {α β : Type*} (f : α → β)
    (ns : List ℕ) (A : List α) :
    ns.splitLengths (A.map f) = (ns.splitLengths A).map (List.map f) := by
  induction ns generalizing A with
  | nil => simp
  | cons n ns ih => simp [List.splitLengths_cons, ← List.map_take, ← List.map_drop, ih]

private theorem splitLengths_lengths {α : Type*} (groups : List (List α)) :
    (groups.map List.length).splitLengths groups.flatten = groups := by
  induction groups with
  | nil => rfl
  | cons G groups ih =>
    simpa only [List.map_cons, List.flatten_cons, List.splitLengths_cons,
      List.take_left, List.drop_left, ih]

/-- Every actual grouping has a finite indexed representation. -/
theorem exists_indexGrouping (groups : List (List ℝ))
    (hne : ∀ G ∈ groups, G ≠ []) :
    ∃ (m : ℕ) (S : List (List (Fin m))) (x : Fin m → ℝ),
      IndexGrouping S ∧ S.length = groups.length ∧
      S.map (List.map x) = groups ∧ List.ofFn x = groups.flatten := by
  let m := groups.flatten.length
  let x : Fin m → ℝ := groups.flatten.get
  let ns := groups.map List.length
  let S : List (List (Fin m)) := ns.splitLengths (List.finRange m)
  have hlen : (List.finRange m).length = ns.sum := by
    simp [m, ns]
  have hflat : S.flatten = List.finRange m :=
    List.flatten_splitLengths _ _ hlen.le
  have hvals : S.map (List.map x) = groups := by
    rw [← splitLengths_map]
    change ns.splitLengths ((List.finRange groups.flatten.length).map groups.flatten.get) = groups
    rw [← List.ofFn_eq_map, List.ofFn_get]
    exact splitLengths_lengths groups
  refine ⟨m, S, x, ⟨?_, hflat ▸ List.Perm.refl _⟩, ?_, hvals, ?_⟩
  · intro I hI hnil
    have hmem : I.map x ∈ groups := by
      rw [← hvals]
      exact List.mem_map.mpr ⟨I, hI, rfl⟩
    exact hne _ hmem (by simp [hnil])
  · simp [S, ns]
  · exact List.ofFn_get groups.flatten

theorem coagulation_coordinate_representation {k : ℕ} (y : Fin k → ℝ) :
    CoagulationRegion (List.ofFn y) ↔
      ∃ (m : ℕ) (S : List (List (Fin m))) (x : Fin m → ℝ),
        IndexGrouping S ∧ S.length = k ∧
        x ∈ atomCoordinateDomain m ∧ coagulationMap k S x = y := by
  constructor
  · intro hy
    rcases (coagulationRegion_iff_groups _).mp hy with ⟨groups, hne, hA, hgroups⟩
    rcases exists_indexGrouping groups hne with ⟨m, S, x, hS, hlen, hvals, hatoms⟩
    have hk : S.length = k := by
      have := congrArg List.length hgroups
      simpa only [List.length_map, List.length_ofFn, ← hlen] using this
    refine ⟨m, S, x, hS, hk, ?_, List.ofFn_injective ?_⟩
    · change AtomRegion (List.ofFn x)
      rwa [hatoms]
    · rw [coagulationMap_ofFn S x hk.ge]
      have heq : S.map (fun I => (I.map x).sum) = List.ofFn y := by
        rw [← hgroups, ← hvals]
        simp only [List.map_map, Function.comp_def]
      rw [heq]
      simp
  · rintro ⟨m, S, x, hS, hk, hx, rfl⟩
    rw [coagulationMap_ofFn S x hk.ge]
    have htake : (S.map (fun I => (I.map x).sum)).take k =
        S.map (fun I => (I.map x).sum) := by
      apply List.take_of_length_le
      simp [hk]
    rw [htake]
    exact indexGrouping_coagulation hS hx

/-- Coagulation is Borel in each actual finite coordinate space. -/
theorem coagulation_coordinate_isSigmaCompact (k : ℕ) :
    IsSigmaCompact {y : Fin k → ℝ | CoagulationRegion (List.ofFn y)} := by
  let shapes (m : ℕ) := {S : List (List (Fin m)) // IndexGrouping S ∧ S.length = k}
  have heq : {y : Fin k → ℝ | CoagulationRegion (List.ofFn y)} =
      ⋃ (m : ℕ) (S : shapes m), coagulationMap k S.1 '' atomCoordinateDomain m := by
    ext y
    simp only [mem_setOf_eq, mem_iUnion, mem_image]
    rw [coagulation_coordinate_representation]
    constructor
    · rintro ⟨m, S, x, hS, hk, hx, hxy⟩
      exact ⟨m, ⟨S, hS, hk⟩, x, hx, hxy⟩
    · rintro ⟨m, S, x, hx, hxy⟩
      exact ⟨m, S.1, x, S.2.1, S.2.2, hx, hxy⟩
  rw [heq]
  apply isSigmaCompact_iUnion
  intro m
  apply isSigmaCompact_iUnion
  intro S
  exact (atomCoordinateDomain_isSigmaCompact m).image (continuous_coagulationMap k S.1)

theorem measurableSet_coagulation_coordinates (k : ℕ) :
    MeasurableSet {y : Fin k → ℝ | CoagulationRegion (List.ofFn y)} := by
  rcases coagulation_coordinate_isSigmaCompact k with ⟨K, hK, hcover⟩
  rw [← hcover]
  exact MeasurableSet.iUnion (fun n => (hK n).measurableSet)

def firstCoordinates (k n : ℕ) (x : Fin (k + n) → ℝ) : Fin k → ℝ :=
  fun i => x (Fin.castAdd n i)

theorem continuous_firstCoordinates (k n : ℕ) : Continuous (firstCoordinates k n) :=
  continuous_pi (fun i => continuous_apply (Fin.castAdd n i))

theorem weightZ_coordinate_representation {k : ℕ} (y : Fin k → ℝ) :
    WeightZ (List.ofFn y) ↔ ∃ (n : ℕ) (x : Fin (k + n) → ℝ),
      CoagulationRegion (List.ofFn x) ∧ firstCoordinates k n x = y := by
  rw [weightZ_iff_append]
  constructor
  · rintro ⟨W, hW⟩
    refine ⟨W.length, Fin.append y W.get, ?_, ?_⟩
    · simpa only [List.ofFn_fin_append, List.ofFn_get] using hW
    · ext i
      simp [firstCoordinates]
  · rintro ⟨n, x, hx, rfl⟩
    refine ⟨List.ofFn (fun i : Fin n => x (Fin.natAdd k i)), ?_⟩
    have hfirst : (fun i : Fin k => x (Fin.castLE (Nat.le_add_right k n) i)) =
        firstCoordinates k n x := by
      funext i
      rfl
    rw [List.ofFn_add, hfirst] at hx
    exact hx

theorem weightZ_coordinate_isSigmaCompact (k : ℕ) :
    IsSigmaCompact {y : Fin k → ℝ | WeightZ (List.ofFn y)} := by
  have heq : {y : Fin k → ℝ | WeightZ (List.ofFn y)} =
      ⋃ n : ℕ, firstCoordinates k n ''
        {x : Fin (k+n) → ℝ | CoagulationRegion (List.ofFn x)} := by
    ext y
    simp only [mem_setOf_eq, mem_iUnion, mem_image, weightZ_coordinate_representation]
  rw [heq]
  exact isSigmaCompact_iUnion _ (fun n =>
    (coagulation_coordinate_isSigmaCompact (k+n)).image (continuous_firstCoordinates k n))

/-- Actual subvector membership is Borel, with no measurability assumption. -/
theorem measurableSet_weightZ_coordinates (k : ℕ) :
    MeasurableSet {y : Fin k → ℝ | WeightZ (List.ofFn y)} := by
  rcases weightZ_coordinate_isSigmaCompact k with ⟨K, hK, hcover⟩
  rw [← hcover]
  exact MeasurableSet.iUnion (fun n => (hK n).measurableSet)

end GoldbachChowla
