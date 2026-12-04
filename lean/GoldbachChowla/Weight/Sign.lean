import GoldbachChowla.Weight.ExplicitWeight
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section

namespace GoldbachChowla

private def weightedSubsetSum (f : List ℝ → ℝ) (U : List ℝ) : ℝ :=
  (U.sublists.map f).sum

private theorem weightedSubsetSum_cons (f : List ℝ → ℝ) (z : ℝ) (V : List ℝ) :
    weightedSubsetSum f (z :: V) = weightedSubsetSum f V +
      weightedSubsetSum (fun W => f (z :: W)) V := by
  have hp := (List.sublists_cons_perm_append z V).map f
  simpa [weightedSubsetSum, List.map_append, List.map_map, Function.comp_def]
    using hp.sum_eq

private theorem weightedSubsetSum_perm (f : List ℝ → ℝ)
    (hf : ∀ U V : List ℝ, U.Perm V → f U = f V)
    {U V : List ℝ} (hp : U.Perm V) :
    weightedSubsetSum f U = weightedSubsetSum f V := by
  induction hp generalizing f with
  | nil => rfl
  | @cons a U V hp ih =>
    rw [weightedSubsetSum_cons, weightedSubsetSum_cons, ih f hf]
    congr 1
    apply ih
    intro A B hAB
    exact hf _ _ (hAB.cons a)
  | swap a b U =>
    simp only [weightedSubsetSum_cons]
    have hs : (fun W => f (a :: b :: W)) = fun W => f (b :: a :: W) := by
      funext W
      exact hf _ _ (List.Perm.swap b a W)
    rw [hs]
    ring
  | trans hp hq ihp ihq => exact (ihp f hf).trans (ihq f hf)

theorem indexSubsetSum_perm {U V : List ℝ} (hp : U.Perm V) :
    indexSubsetSum U = indexSubsetSum V :=
  weightedSubsetSum_perm explicitWeight (fun _ _ h => explicitWeight_perm h) hp

theorem indexSubsetSum_cons (z : ℝ) (V : List ℝ) :
    indexSubsetSum (z :: V) = indexSubsetSum V +
      (V.sublists.map (fun W => explicitWeight (z :: W))).sum := by
  have hp := (List.sublists_cons_perm_append z V).map explicitWeight
  simpa [indexSubsetSum, List.map_append, List.map_map, Function.comp_def]
    using hp.sum_eq

/-- This theorem concerns the actual weight and actual rough coagulation region;
    no expanded-domain sign premise is supplied by the caller. -/
theorem indexSubsetSum_eq_zero_of_small_head {z : ℝ} {V : List ℝ}
    (hU : WeightH (z :: V)) (hzsmall : z ≤ 1 / 8) :
    indexSubsetSum (z :: V) = 0 := by
  have hrough := hU.2.1
  have hznu : weightNu ≤ z := hrough z (by simp)
  have hz : 0 ≤ z := le_trans (by norm_num [weightNu]) hznu
  have hZU := weightZ_of_coagulation hU.1
  rw [indexSubsetSum_cons, indexSubsetSum, ← List.sum_map_add]
  apply List.sum_eq_zero
  intro a ha
  rcases List.mem_map.mp ha with ⟨W, hW, rfl⟩
  have hsub : W.Sublist V := List.mem_sublists.mp hW
  have hZW : WeightZ (z :: W) := weightZ_sublist hZU (hsub.cons₂ z)
  have hRW : ∀ w ∈ z :: W, weightNu ≤ w :=
    fun w hw => hrough w ((hsub.cons₂ z).subset hw)
  rw [g_pair_cancel_small_coordinate hz hzsmall hZW hRW]
  exact add_neg_cancel _

theorem indexSubsetSum_eq_zero_of_small_coordinate {U : List ℝ}
    (hU : WeightH U) (hsmall : ∃ z ∈ U, z ≤ 1 / 8) : indexSubsetSum U = 0 := by
  rcases hsmall with ⟨z, hz, hzs⟩
  rcases List.append_of_mem hz with ⟨A, B, rfl⟩
  have hp : (A ++ z :: B).Perm (z :: (A ++ B)) := List.perm_middle
  have hrough : ∀ u ∈ z :: (A ++ B), weightNu ≤ u :=
    fun u hu => hU.2.1 u (hp.mem_iff.mpr hu)
  have hH : WeightH (z :: (A ++ B)) :=
    ⟨coagulationRegion_perm hp hU.1, hrough, by simpa only [← hp.length_eq] using hU.2.2⟩
  rw [indexSubsetSum_perm hp]
  exact indexSubsetSum_eq_zero_of_small_head hH hzs

/-- A numerical bound for any index subset sum; multiplicities are retained. -/
theorem abs_indexSubsetSum_le (U : List ℝ) :
    |indexSubsetSum U| ≤ (2 : ℝ) ^ U.length * (16 / 5) := by
  have hb : ∀ xs : List (List ℝ),
      |(xs.map explicitWeight).sum| ≤ (xs.length : ℝ) * (16 / 5) := by
    intro xs
    induction xs with
    | nil => simp
    | cons W xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      calc
        |explicitWeight W + (xs.map explicitWeight).sum|
            ≤ |explicitWeight W| + |(xs.map explicitWeight).sum| := abs_add_le _ _
        _ ≤ 16 / 5 + (xs.length : ℝ) * (16 / 5) :=
          add_le_add (abs_explicitWeight_le W) ih
        _ = ((xs.length : ℝ) + 1) * (16 / 5) := by ring
  simpa [indexSubsetSum, List.length_sublists] using hb U.sublists

private theorem length_mul_lt_sum (r : ℝ) (U : List ℝ) (hne : U ≠ [])
    (h : ∀ u ∈ U, r < u) : (U.length : ℝ) * r < U.sum := by
  induction U with
  | nil => exact False.elim (hne rfl)
  | cons a t ih =>
    have ha := h a (by simp)
    by_cases ht : t = []
    · subst t
      simpa using ha
    · have hb := ih ht (fun u hu => h u (by simp [hu]))
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.sum_cons]
      nlinarith

theorem exists_small_coordinate_of_length_ge_eight {U : List ℝ}
    (hU : CoagulationRegion U) (hlen : 8 ≤ U.length) :
    ∃ z ∈ U, z ≤ 1 / 8 := by
  by_contra h
  push_neg at h
  have hne : U ≠ [] := by intro he; simp [he] at hlen
  have hs := length_mul_lt_sum (1 / 8) U hne
    (fun z hz => h z hz)
  have hl : (8 : ℝ) ≤ U.length := by exact_mod_cast hlen
  rw [coagulationRegion_sum hU] at hs
  nlinarith

theorem indexSubsetSum_eq_zero_of_length_ge_eight {U : List ℝ}
    (hU : WeightH U) (hlen : 8 ≤ U.length) : indexSubsetSum U = 0 :=
  indexSubsetSum_eq_zero_of_small_coordinate hU
    (exists_small_coordinate_of_length_ge_eight hU.1 hlen)

theorem explicitWeight_singleton {z : ℝ} (hZ : WeightZ [z]) (hnu : weightNu ≤ z) :
    explicitWeight [z] = if z < weightTheta then -1 else 0 := by
  classical
  have hG : WeightG1 [z] ↔ z < weightTheta := by
    simp [WeightG1, hZ, hnu, WeightLow]
  by_cases hl : z < weightTheta
  · rw [explicitWeight, if_pos (hG.mpr hl), if_pos hl]
    by_cases hs : z ≤ (8 : ℝ)⁻¹
    · simp [weightRaw, weightSmallCoordinates, weightLargeCoordinates,
        weightBase, List.filter_cons, hs, not_lt.mpr hs]
    · have hlarge : (8 : ℝ)⁻¹ < z := lt_of_not_ge hs
      simp [weightRaw, weightSmallCoordinates, weightLargeCoordinates,
        weightBase, List.filter_cons, hs, hlarge]
  · rw [if_neg hl, explicitWeight, if_neg (fun h => hl (hG.mp h))]

theorem indexSubsetSum_two_eq_zero {a b : ℝ} (hU : WeightH [a, b]) :
    indexSubsetSum [a, b] = 0 := by
  have htot : a + b = 1 := by simpa using coagulationRegion_sum hU.1
  have hZ := weightZ_of_coagulation hU.1
  have hA : WeightZ [a] := weightZ_sublist hZ (by simp)
  have hB : WeightZ [b] := weightZ_sublist hZ (by simp)
  have ha := explicitWeight_singleton hA (hU.2.1 a (by simp))
  have hb := explicitWeight_singleton hB (hU.2.1 b (by simp))
  have hf : explicitWeight [a, b] = 0 := by
    apply explicitWeight_eq_zero_of_not_memG1
    intro hh
    have hlo := hh.2.2
    unfold WeightLow weightTheta at hlo
    simp only [List.sum_cons, List.sum_nil, add_zero] at hlo
    linarith
  have heq : indexSubsetSum [a, b] =
      1 + (if a < weightTheta then -1 else 0) +
        (if b < weightTheta then -1 else 0) := by
    simp [indexSubsetSum, List.sublists_cons, List.filter_cons,
      explicitWeight_empty, ha, hb, hf, add_comm, add_left_comm, add_assoc]
  rw [heq]
  have hba := low_or_high_of_weightZ hA
  have hbb := low_or_high_of_weightZ hB
  simp only [WeightLow, WeightHigh, List.sum_cons, List.sum_nil, add_zero] at hba hbb
  by_cases hla : a < weightTheta <;> by_cases hlb : b < weightTheta
  · unfold weightTheta at hla hlb
    linarith
  · simp [hla, hlb]
  · simp [hla, hlb]
  · have haa := hba.resolve_left hla
    have hbbb := hbb.resolve_left hlb
    linarith

end GoldbachChowla
