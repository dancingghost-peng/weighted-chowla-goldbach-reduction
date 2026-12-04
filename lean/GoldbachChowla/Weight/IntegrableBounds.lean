import GoldbachChowla.Weight.DensitySign
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Order.Compact

/-! Actual uniform bounds and compact support of the density integrands.
Only measurability remains as a premise of the final integrability bridge. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open MeasureTheory

namespace GoldbachChowla

def lossUniformBound (r : ℕ) : ℝ :=
  (2 : ℝ)^(r+1) * (16/5) / weightNu^(r+1)

def lossSupportBox (r : ℕ) : Set (Fin r → ℝ) :=
  Set.Icc (fun _ => weightNu) (fun _ => 1)

theorem weightNu_pos : 0 < weightNu := by norm_num [weightNu]

theorem list_prod_ge_rough_power (U : List ℝ)
    (hU : ∀ u ∈ U, weightNu ≤ u) : weightNu^U.length ≤ U.prod := by
  induction U with
  | nil => simp
  | cons u U ih =>
    have hu : weightNu ≤ u := hU u (by simp)
    have ht : ∀ v ∈ U, weightNu ≤ v := fun v hv => hU v (by simp [hv])
    have hn : 0 ≤ U.prod := (pow_nonneg weightNu_pos.le _).trans (ih ht)
    simpa only [List.length_cons, List.prod_cons, pow_succ, mul_comm] using
      mul_le_mul hu (ih ht) (pow_nonneg weightNu_pos.le _) (weightNu_pos.le.trans hu)

private theorem member_le_nonnegative_sum (U : List ℝ)
    (hU : ∀ u ∈ U, 0 ≤ u) (u : ℝ) (hu : u ∈ U) : u ≤ U.sum := by
  induction U with
  | nil => simp at hu
  | cons v U ih =>
    have hv := hU v (by simp)
    have ht : ∀ w ∈ U, 0 ≤ w := fun w hw => hU w (by simp [hw])
    simp only [List.mem_cons] at hu
    rw [List.sum_cons]
    rcases hu with rfl | hu
    · exact le_add_of_nonneg_right (List.sum_nonneg ht)
    · exact (ih ht hu).trans (le_add_of_nonneg_left hv)

theorem actualLossIntegrand_abs_le (r : ℕ) (x : Fin r → ℝ) :
    |actualLossIntegrand r x| ≤ lossUniformBound r := by
  classical
  have hnum : 0 ≤ (2 : ℝ)^(r+1) * (16/5) := by positivity
  have hden : 0 < weightNu^(r+1) := pow_pos weightNu_pos _
  unfold actualLossIntegrand
  split_ifs with hx
  · have hprod : weightNu^(r+1) ≤ (projectionVector r x).prod := by
      simpa only [projectionVector_length] using
        list_prod_ge_rough_power _ hx.1.2.1
    have hprodpos : 0 < (projectionVector r x).prod := hden.trans_le hprod
    rw [abs_div, abs_neg, abs_of_pos hprodpos]
    calc
      _ ≤ ((2 : ℝ)^(r+1) * (16/5)) / (projectionVector r x).prod := by
        apply div_le_div_of_nonneg_right _ hprodpos.le
        simpa only [projectionVector_length] using abs_indexSubsetSum_le (projectionVector r x)
      _ ≤ lossUniformBound r := div_le_div_of_nonneg_left hnum hden hprod
  · simpa [lossUniformBound] using div_nonneg hnum hden.le

theorem actualDensityDomain_subset_box (r : ℕ) (x : Fin r → ℝ)
    (hx : actualDensityDomain r x) : x ∈ lossSupportBox r := by
  have hm (i : Fin r) : x i ∈ projectionVector r x := by
    apply List.mem_append_left
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  refine ⟨?_, ?_⟩
  · intro i
    exact hx.1.2.1 _ (hm i)
  · intro i
    have hsum := member_le_nonnegative_sum (projectionVector r x)
      (fun u hu => (projectionVector_positive_on_domain r x hx u hu).le) (x i) (hm i)
    simpa only [projectionVector_sum] using hsum

theorem actualLossIntegrand_support_subset_box (r : ℕ) :
    Function.support (actualLossIntegrand r) ⊆ lossSupportBox r := by
  intro x hx
  by_cases hd : actualDensityDomain r x
  · exact actualDensityDomain_subset_box r x hd
  · exact False.elim (hx (actualLossIntegrand_eq_zero_of_not_domain r x hd))

theorem lossSupportBox_compact (r : ℕ) : IsCompact (lossSupportBox r) := isCompact_Icc

theorem actualLossIntegrand_integrable_of_aestronglyMeasurable (r : ℕ)
    (h : AEStronglyMeasurable (actualLossIntegrand r) volume) :
    Integrable (actualLossIntegrand r) := by
  apply (integrableOn_iff_integrable_of_support_subset
    (actualLossIntegrand_support_subset_box r)).mp
  apply IntegrableOn.of_bound (lossSupportBox_compact r).measure_lt_top h.restrict (lossUniformBound r)
  exact Filter.Eventually.of_forall (fun x => by
    simpa only [Real.norm_eq_abs] using actualLossIntegrand_abs_le r x)

end GoldbachChowla
