import GoldbachChowla.Weight.Geometry

set_option autoImplicit false
noncomputable section

namespace GoldbachChowla

attribute [local instance] Classical.propDecidable

def weightSmallCoordinates (V : List ℝ) : List ℝ :=
  V.filter (fun v => decide (v ≤ 1 / 8))

def weightLargeCoordinates (V : List ℝ) : List ℝ :=
  V.filter (fun v => decide (1 / 8 < v))

/-- The function `d` from the manuscript, including the strict quarter endpoint. -/
def weightBase (V : List ℝ) : ℝ :=
  if V.length = 0 then 1
  else if V.length = 1 then -1
  else if V.length = 2 then
    if ∀ v ∈ V, v < 1 / 4 then 2 / 5 else 1
  else if V.length = 3 then -16 / 5 else 0

def weightRaw (V : List ℝ) : ℝ :=
  (-1) ^ (weightSmallCoordinates V).length * weightBase (weightLargeCoordinates V)

/-- Actual weight: membership in the actual subvector region is retained. -/
def explicitWeight (V : List ℝ) : ℝ := if WeightG1 V then weightRaw V else 0

/-- List.sublists retains every index selection, including repeated equal values. -/
def indexSubsetSum (U : List ℝ) : ℝ := (U.sublists.map explicitWeight).sum

theorem abs_weightBase_le (V : List ℝ) : |weightBase V| ≤ 16 / 5 := by
  unfold weightBase
  split_ifs <;> norm_num

theorem abs_weightRaw_le (V : List ℝ) : |weightRaw V| ≤ 16 / 5 := by
  simpa [weightRaw, abs_mul, abs_pow] using abs_weightBase_le (weightLargeCoordinates V)

theorem abs_explicitWeight_le (V : List ℝ) : |explicitWeight V| ≤ 16 / 5 := by
  unfold explicitWeight
  split
  · exact abs_weightRaw_le _
  · norm_num

theorem explicitWeight_eq_zero_of_not_memG1 {V : List ℝ} (hV : ¬WeightG1 V) :
    explicitWeight V = 0 := if_neg hV

theorem explicitWeight_support {V : List ℝ} (hV : explicitWeight V ≠ 0) :
    WeightZ V ∧ (∀ v ∈ V, weightNu ≤ v) ∧ V.sum < weightTheta := by
  by_cases h : WeightG1 V
  · exact h
  · exact False.elim (hV (explicitWeight_eq_zero_of_not_memG1 h))

theorem explicitWeight_empty : explicitWeight [] = 1 := by
  simp [explicitWeight, weightG1_empty, weightRaw, weightSmallCoordinates,
    weightLargeCoordinates, weightBase]

theorem weightRaw_cons_small {z : ℝ} (V : List ℝ) (hz : z ≤ 1 / 8) :
    weightRaw (z :: V) = -weightRaw V := by
  have hsmall : z ≤ (8 : ℝ)⁻¹ := by simpa only [one_div] using hz
  have hlarge : ¬(8 : ℝ)⁻¹ < z := not_lt.mpr hsmall
  simp [weightRaw, weightSmallCoordinates, weightLargeCoordinates,
    hsmall, hlarge, pow_succ, List.filter_cons]

theorem weightG1_cons_small_iff {z : ℝ} {V : List ℝ}
    (hz : 0 ≤ z) (hzsmall : z ≤ 1 / 8) (hZ : WeightZ (z :: V))
    (hrough : ∀ v ∈ z :: V, weightNu ≤ v) :
    WeightG1 (z :: V) ↔ WeightG1 V := by
  have hVZ := weightZ_sublist hZ (List.sublist_cons_self z V)
  have hVr : ∀ v ∈ V, weightNu ≤ v := fun v hv => hrough v (by simp [hv])
  have hlo := low_stable_under_small_coordinate hz hzsmall hZ
  constructor
  · intro h
    exact ⟨hVZ, hVr, hlo.mp h.2.2⟩
  · intro h
    exact ⟨hZ, hrough, hlo.mpr h.2.2⟩

theorem g_pair_cancel_small_coordinate {z : ℝ} {V : List ℝ}
    (hz : 0 ≤ z) (hzsmall : z ≤ 1 / 8) (hZ : WeightZ (z :: V))
    (hrough : ∀ v ∈ z :: V, weightNu ≤ v) :
    explicitWeight (z :: V) = -explicitWeight V := by
  have hiff := weightG1_cons_small_iff hz hzsmall hZ hrough
  by_cases hV : WeightG1 V
  · rw [explicitWeight, if_pos (hiff.mpr hV), explicitWeight, if_pos hV]
    exact weightRaw_cons_small V hzsmall
  · rw [explicitWeight, if_neg (fun h => hV (hiff.mp h)), explicitWeight, if_neg hV]
    simp

theorem weightBase_perm {U V : List ℝ} (hp : U.Perm V) : weightBase U = weightBase V := by
  have hlen := hp.length_eq
  have hmem : (∀ u ∈ U, u < (1 / 4 : ℝ)) ↔ ∀ v ∈ V, v < (1 / 4 : ℝ) := by
    constructor <;> intro h x hx
    · exact h x (hp.mem_iff.mpr hx)
    · exact h x (hp.mem_iff.mp hx)
  simp only [weightBase, hlen, hmem]

theorem weightRaw_perm {U V : List ℝ} (hp : U.Perm V) : weightRaw U = weightRaw V := by
  have hs := (hp.filter (fun v => decide (v ≤ (1 / 8 : ℝ)))).length_eq
  have hl := weightBase_perm (hp.filter (fun v => decide ((1 / 8 : ℝ) < v)))
  unfold weightRaw weightSmallCoordinates weightLargeCoordinates
  rw [hs, hl]

theorem explicitWeight_perm {U V : List ℝ} (hp : U.Perm V) :
    explicitWeight U = explicitWeight V := by
  have hrough : (∀ u ∈ U, weightNu ≤ u) ↔ ∀ v ∈ V, weightNu ≤ v := by
    constructor <;> intro h x hx
    · exact h x (hp.mem_iff.mpr hx)
    · exact h x (hp.mem_iff.mp hx)
  have hG : WeightG1 U ↔ WeightG1 V := by
    simp only [WeightG1, weightZ_perm hp, hrough, WeightLow, hp.sum_eq]
  simp only [explicitWeight, hG, weightRaw_perm hp]

end GoldbachChowla
