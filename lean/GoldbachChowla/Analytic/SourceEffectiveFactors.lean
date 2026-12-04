import GoldbachChowla.Analytic.SourceFiniteFactorFormula

/-! Exact cancellations reduce the actual nonzero composite source to
three through seven prime factors. These statements concern the original
source, including its squarefree, shell, and unit restrictions. -/
set_option autoImplicit false
noncomputable section

namespace GoldbachChowla

theorem actualSource_nonzero_subsetCharge (s : Shell) (N n : ℕ)
    (hF : actualSource s N n ≠ 0) : indexSubsetSum (logVector n n) ≠ 0 := by
  have hs := actualSource_nonzero_sourceFactorSupport s N n hF
  rw [actualSource_finite_factor_formula, if_pos hs] at hF
  exact (mul_ne_zero_iff.mp hF).2

theorem actualSource_composite_weightH (s : Shell) (N n : ℕ)
    (hF : actualSource s N n ≠ 0) (hcomp : ¬ n.Prime) : WeightH (logVector n n) := by
  obtain ⟨_,_,hn,hrough,_,hshape⟩ := actualSource_nonzero_sourceFactorSupport s N n hF
  have hcoag : CoagulationRegion (logVector n n) := hshape.resolve_left hcomp
  exact logVector_weightH_of_rough_composite n hn hrough hcoag hcomp

theorem actualSource_nonzero_factor_count_le_seven (s : Shell) (N n : ℕ)
    (hF : actualSource s N n ≠ 0) : n.primeFactorsList.length ≤ 7 := by
  by_cases hp : n.Prime
  · simp only [Nat.primeFactorsList_prime hp, List.length_singleton]
    omega
  · have hH := actualSource_composite_weightH s N n hF hp
    have hcharge := actualSource_nonzero_subsetCharge s N n hF
    by_contra hlen
    apply hcharge
    apply indexSubsetSum_eq_zero_of_length_ge_eight hH
    rw [logVector_length]
    omega

theorem actualSource_composite_factor_count_range (s : Shell) (N n : ℕ)
    (hF : actualSource s N n ≠ 0) (hcomp : ¬ n.Prime) :
    3 ≤ n.primeFactorsList.length ∧ n.primeFactorsList.length ≤ 7 := by
  have hH := actualSource_composite_weightH s N n hF hcomp
  have htwo : 2 ≤ n.primeFactorsList.length := by
    simpa only [logVector_length] using hH.2.2
  have hnotTwo : n.primeFactorsList.length ≠ 2 := by
    intro hlen
    have hloglen : (logVector n n).length = 2 := by rwa [logVector_length]
    obtain ⟨a,b,hab⟩ := List.length_eq_two.mp hloglen
    have hzero : indexSubsetSum (logVector n n) = 0 := by
      rw [hab]
      exact indexSubsetSum_two_eq_zero (by simpa only [hab] using hH)
    exact actualSource_nonzero_subsetCharge s N n hF hzero
  exact ⟨by omega,actualSource_nonzero_factor_count_le_seven s N n hF⟩

theorem actualSource_composite_coordinates_gt_eighth (s : Shell) (N n : ℕ)
    (hF : actualSource s N n ≠ 0) (hcomp : ¬ n.Prime) :
    ∀ z ∈ logVector n n, (1/8 : ℝ) < z := by
  intro z hz
  by_contra hsmall
  have hzero := indexSubsetSum_eq_zero_of_small_coordinate
    (actualSource_composite_weightH s N n hF hcomp) ⟨z,hz,le_of_not_gt hsmall⟩
  exact actualSource_nonzero_subsetCharge s N n hF hzero

end GoldbachChowla
