import GoldbachChowla.Certificate.CellPartition

/-! The actual bit-vector children partition the actual half-open parent
cube. No ordering condition is imposed on a child prefix. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla.Certificate

theorem binaryVectors_length (r : ℕ) (bits : List Bool)
    (hb : bits ∈ binaryVectors r) : bits.length = r := by
  induction r generalizing bits with
  | zero =>
    simp only [binaryVectors, List.mem_singleton] at hb
    subst bits
    rfl
  | succ r ih =>
    obtain ⟨v, hv, hb⟩ := List.mem_flatMap.mp hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact congrArg Nat.succ (ih v hv)

theorem mem_binaryVectors (bits : List Bool) : bits ∈ binaryVectors bits.length := by
  induction bits with
  | nil => simp [binaryVectors]
  | cons b bits ih =>
    apply List.mem_flatMap.mpr
    refine ⟨bits, ih, ?_⟩
    cases b <;> simp

theorem mem_binaryVectors_iff (r : ℕ) (bits : List Bool) :
    bits ∈ binaryVectors r ↔ bits.length = r := by
  constructor
  · exact binaryVectors_length r bits
  · intro h
    simpa only [h] using mem_binaryVectors bits

def ChildRelation (t u : List ℕ) : Prop :=
  List.Forall₂ (fun a b => b = 2 * a ∨ b = 2 * a + 1) t u

theorem childRelation_zipWith (t : List ℕ) (bits : List Bool)
    (hbits : bits.length = t.length) :
    ChildRelation t (List.zipWith (fun a b => 2 * a + if b then 1 else 0) t bits) := by
  induction t generalizing bits with
  | nil =>
    have hb : bits = [] := List.length_eq_zero_iff.mp hbits
    subst bits
    exact List.Forall₂.nil
  | cons a t ih =>
    cases bits with
    | nil => simp at hbits
    | cons b bits =>
      apply List.Forall₂.cons
      · cases b <;> simp
      · exact ih bits (by simpa using hbits)

theorem childRelation_exists_bits {t u : List ℕ} (h : ChildRelation t u) :
    ∃ bits : List Bool, bits.length = t.length ∧
      List.zipWith (fun a b => 2 * a + if b then 1 else 0) t bits = u := by
  induction h with
  | nil => exact ⟨[], rfl, rfl⟩
  | @cons a b t u hab htu ih =>
    obtain ⟨bits, hlen, hzip⟩ := ih
    rcases hab with rfl | rfl
    · exact ⟨false :: bits, by simp [hlen], by simp [hzip]⟩
    · exact ⟨true :: bits, by simp [hlen], by simp [hzip]⟩

theorem mem_children_iff (t u : List ℕ) : u ∈ children t ↔ ChildRelation t u := by
  constructor
  · intro hu
    obtain ⟨bits, hb, rfl⟩ := List.mem_map.mp hu
    exact childRelation_zipWith t bits (binaryVectors_length t.length bits hb)
  · intro h
    obtain ⟨bits, hlen, rfl⟩ := childRelation_exists_bits h
    exact List.mem_map.mpr ⟨bits, (mem_binaryVectors_iff t.length bits).mpr hlen, rfl⟩

theorem children_length (t u : List ℕ) (hu : u ∈ children t) :
    u.length = t.length :=
  ((mem_children_iff t u).mp hu).length_eq.symm

theorem floor_double_child (n a : ℕ) (z : ℝ)
    (hz : (a : ℝ) ≤ (n : ℝ) * z ∧ (n : ℝ) * z < (a : ℝ) + 1) :
    ⌊((2 * n : ℕ) : ℝ) * z⌋₊ = 2 * a ∨
      ⌊((2 * n : ℕ) : ℝ) * z⌋₊ = 2 * a + 1 := by
  have hnonneg : 0 ≤ ((2 * n : ℕ) : ℝ) * z := by
    push_cast
    nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  have hlo : 2 * a ≤ ⌊((2 * n : ℕ) : ℝ) * z⌋₊ := by
    apply (Nat.le_floor_iff hnonneg).mpr
    push_cast
    nlinarith [hz.1]
  have hhi : ⌊((2 * n : ℕ) : ℝ) * z⌋₊ < 2 * a + 2 := by
    apply (Nat.floor_lt hnonneg).mpr
    push_cast
    nlinarith [hz.2]
  omega

theorem floorPrefix_double_mem_children (n : ℕ) (hn : 0 < n) (r : ℕ)
    (t : List ℕ) (ht : t.length = r) (x : Fin r → ℝ)
    (hx : x ∈ halfOpenProjectionCell n r t) :
    floorPrefix (2 * n) (List.ofFn x) ∈ children t := by
  apply (mem_children_iff t _).mpr
  have hcoords := (mem_halfOpenProjectionCell_iff n hn r t x).mp hx
  apply List.forall₂_of_length_eq_of_get (by simp [floorPrefix, ht])
  intro i hit hic
  have hir : i < r := by omega
  have h := hcoords ⟨i, hir⟩
  rw [List.getD_eq_getElem t 0 hit] at h
  simpa only [List.get_eq_getElem, floorPrefix, List.getElem_map,
    List.getElem_ofFn] using floor_double_child n t[i] (x ⟨i, hir⟩) h

theorem halfOpenProjectionCell_children_cover (n : ℕ) (hn : 0 < n) (r : ℕ)
    (t : List ℕ) (ht : t.length = r) (x : Fin r → ℝ)
    (hx : x ∈ halfOpenProjectionCell n r t) :
    ∃ u ∈ children t, x ∈ halfOpenProjectionCell (2 * n) r u := by
  refine ⟨floorPrefix (2 * n) (List.ofFn x),
    floorPrefix_double_mem_children n hn r t ht x hx, ?_⟩
  apply mem_halfOpenProjectionCell_floorPrefix (2 * n) (by omega) r x
  intro i
  have h := ((mem_halfOpenProjectionCell_iff n hn r t x).mp hx i).1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  nlinarith [(Nat.cast_nonneg (t.getD i 0) : (0 : ℝ) ≤ t.getD i 0)]

theorem halfOpenProjectionCell_child_subset (n : ℕ) (hn : 0 < n) (r : ℕ)
    (t u : List ℕ) (ht : t.length = r) (hu : u ∈ children t) :
    halfOpenProjectionCell (2 * n) r u ⊆ halfOpenProjectionCell n r t := by
  intro x hx
  have hcoords := (mem_halfOpenProjectionCell_iff (2 * n) (by omega) r u x).mp hx
  apply (mem_halfOpenProjectionCell_iff n hn r t x).mpr
  intro i
  have hit : (i : ℕ) < t.length := by simpa only [ht] using i.isLt
  have hiu : (i : ℕ) < u.length := by rwa [children_length t u hu]
  have hrel := ((mem_children_iff t u).mp hu).get hit hiu
  have h := hcoords i
  rw [List.getD_eq_getElem t 0 hit]
  rw [List.getD_eq_getElem u 0 hiu] at h
  simp only [List.get_eq_getElem] at hrel
  rcases hrel with hrel | hrel <;> rw [hrel] at h <;> push_cast at h <;>
    constructor <;> nlinarith [h.1, h.2]

theorem halfOpenProjectionCell_eq_children_union (n : ℕ) (hn : 0 < n) (r : ℕ)
    (t : List ℕ) (ht : t.length = r) :
    halfOpenProjectionCell n r t =
      ⋃ u ∈ (children t).toFinset, halfOpenProjectionCell (2 * n) r u := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨u, hu, hxu⟩ := halfOpenProjectionCell_children_cover n hn r t ht x hx
    exact Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨List.mem_toFinset.mpr hu, hxu⟩⟩
  · intro x hx
    obtain ⟨u, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hu, hxu⟩ := Set.mem_iUnion.mp hx
    exact halfOpenProjectionCell_child_subset n hn r t u ht (List.mem_toFinset.mp hu) hxu

end GoldbachChowla.Certificate
