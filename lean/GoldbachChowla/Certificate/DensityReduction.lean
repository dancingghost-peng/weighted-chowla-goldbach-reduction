import GoldbachChowla.Weight.Density
import GoldbachChowla.Weight.Sign
import GoldbachChowla.Certificate.RecordedArithmetic

/-! Exact reduction of the actual k=2,...,16 integral to the five nontrivial
loss integrals. Their numerical upper bounds are still explicit hypotheses. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open MeasureTheory

namespace GoldbachChowla

theorem actualLossIntegrand_one (x : Fin 1 → ℝ) : actualLossIntegrand 1 x = 0 := by
  unfold actualLossIntegrand
  split_ifs with hx
  · have hlen : (projectionVector 1 x).length = 2 := projectionVector_length 1 x
    obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
    have hz : indexSubsetSum (projectionVector 1 x) = 0 := by
      rw [hab]
      exact indexSubsetSum_two_eq_zero (by simpa only [hab] using hx.1)
    simp only [hz, neg_zero, zero_div]
  · rfl

theorem actualLossIntegrand_high (r : ℕ) (hr : 7 ≤ r) (x : Fin r → ℝ) :
    actualLossIntegrand r x = 0 := by
  unfold actualLossIntegrand
  split_ifs with hx
  · have hlen : 8 ≤ (projectionVector r x).length := by
      rw [projectionVector_length]
      omega
    rw [indexSubsetSum_eq_zero_of_length_ge_eight hx.1 hlen, neg_zero, zero_div]
  · rfl

theorem actualDensityLoss_one : actualDensityLoss 1 = 0 := by
  simp [actualDensityLoss, actualLossIntegrand_one]

theorem actualDensityLoss_high (r : ℕ) (hr : 7 ≤ r) : actualDensityLoss r = 0 := by
  simp only [actualDensityLoss, actualLossIntegrand_high r hr, integral_zero]

theorem actualDensity_eq_five :
    actualDensity = 1-(actualDensityLoss 2+actualDensityLoss 3+
      actualDensityLoss 4+actualDensityLoss 5+actualDensityLoss 6) := by
  have hsubset : Finset.Icc 2 6 ⊆ Finset.Icc 1 15 := by decide
  have hsum : (∑ r ∈ Finset.Icc 1 15, actualDensityLoss r) =
      ∑ r ∈ Finset.Icc 2 6, actualDensityLoss r := by
    symm
    apply Finset.sum_subset hsubset
    intro r hr hnot
    have hrange := Finset.mem_Icc.mp hr
    have hcases : r = 1 ∨ 7 ≤ r := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
      omega
    rcases hcases with rfl | hlarge
    · exact actualDensityLoss_one
    · exact actualDensityLoss_high r hlarge
  unfold actualDensity
  rw [hsum]
  have hset : Finset.Icc 2 6 = {2,3,4,5,6} := by decide
  rw [hset]
  norm_num [Finset.sum_insert, Finset.sum_singleton]
  <;> ring

theorem actual_density_lower_of_five_integral_bounds
    (h2 : actualDensityLoss 2 ≤ 69172732674553/10^14)
    (h3 : actualDensityLoss 3 ≤ 7158299051598/10^14)
    (h4 : actualDensityLoss 4 ≤ 245755179053/10^14)
    (h5 : actualDensityLoss 5 ≤ 13763939729/10^14)
    (h6 : actualDensityLoss 6 ≤ 1486659363/10^14) :
    2925995311963/12500000000000 ≤ actualDensity := by
  rw [actualDensity_eq_five]
  exact Certificate.density_of_five_integral_bounds _ _ _ _ _ h2 h3 h4 h5 h6

end GoldbachChowla
