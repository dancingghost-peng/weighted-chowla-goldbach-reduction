import GoldbachChowla.Analytic.SourceUnitMassLower
import Mathlib.Tactic

/-! Exact arithmetic support of the unprojected actual source. Only the
N-unit condition has been removed; shell, coagulation, roughness and
squarefree restrictions retain their original meanings. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

def unprojectedSourceFactorSupport (s : Shell) (N n : ℕ) : Prop :=
  shellMem s N n ∧ 1 < n ∧ AllPrimeFactorsRough n ∧ Squarefree n ∧
    (n.Prime ∨ CoagulationRegion (logVector n n))

theorem unprojectedSource_support (s : Shell) (N n : ℕ)
    (hF : unprojectedSource s N n ≠ 0) :
    shellMem s N n ∧ sourceRegion s N n := by
  by_contra h
  exact hF (by simp [unprojectedSource, h])

theorem unprojectedSource_integerWeight_ne_zero (s : Shell) (N n : ℕ)
    (hF : unprojectedSource s N n ≠ 0) : integerWeight n ≠ 0 := by
  intro hz
  exact hF (by simp [unprojectedSource, hz])

theorem unprojectedSource_nonzero_gt_one (s : Shell) (N n : ℕ)
    (hF : unprojectedSource s N n ≠ 0) : 1 < n :=
  integerWeight_ne_zero_gt_one n (unprojectedSource_integerWeight_ne_zero s N n hF)

theorem unprojectedSource_nonzero_rough (s : Shell) (N n : ℕ)
    (hF : unprojectedSource s N n ≠ 0) : AllPrimeFactorsRough n := by
  have hreg := (unprojectedSource_support s N n hF).2
  rcases hreg with hp | hc
  · exact allPrimeFactorsRough_prime n hp.2
  · exact integerWeight_nonzero_rough_of_coagulation n
      (unprojectedSource_nonzero_gt_one s N n hF) hc.1.2.2
      (unprojectedSource_integerWeight_ne_zero s N n hF)

theorem unprojectedSource_nonzero_squarefree (s : Shell) (N n : ℕ)
    (hF : unprojectedSource s N n ≠ 0) : Squarefree n := by
  have hreg := (unprojectedSource_support s N n hF).2
  rcases hreg with hp | hc
  · exact hp.2.prime.squarefree
  · exact squarefree_of_rough_of_no_large_square n
      (unprojectedSource_nonzero_rough s N n hF) hc.2

theorem unprojectedSourceFactorSupport_sourceRegion (s : Shell) (N n : ℕ)
    (h : unprojectedSourceFactorSupport s N n) : sourceRegion s N n := by
  obtain ⟨hJ, hn, hrough, hsq, hshape⟩ := h
  rcases hshape with hp | hcoag
  · exact Or.inl ⟨hJ, hp⟩
  · by_cases hp : n.Prime
    · exact Or.inl ⟨hJ, hp⟩
    · exact Or.inr ⟨⟨hJ, hp, hcoag⟩, not_largeSquareCorrection_of_squarefree hsq⟩

theorem unprojectedSource_nonzero_factorSupport (s : Shell) (N n : ℕ)
    (hF : unprojectedSource s N n ≠ 0) : unprojectedSourceFactorSupport s N n := by
  obtain ⟨hJ, hregion⟩ := unprojectedSource_support s N n hF
  refine ⟨hJ, unprojectedSource_nonzero_gt_one s N n hF,
    unprojectedSource_nonzero_rough s N n hF,
    unprojectedSource_nonzero_squarefree s N n hF, ?_⟩
  rcases hregion with hp | hc
  · exact Or.inl hp.2
  · exact Or.inr hc.1.2.2

theorem unprojectedSource_finite_factor_formula (s : Shell) (N n : ℕ) :
    unprojectedSource s N n = if unprojectedSourceFactorSupport s N n then
      Real.log n * indexSubsetSum (logVector n n) else 0 := by
  by_cases h : unprojectedSourceFactorSupport s N n
  · have hregion := unprojectedSourceFactorSupport_sourceRegion s N n h
    rw [if_pos h]
    obtain ⟨hJ, hn, hrough, hsq, hshape⟩ := h
    have hweight := integerWeight_eq_indexSubsetSum_of_rough_squarefree n hn hrough hsq
    have hsupport : shellMem s N n ∧ sourceRegion s N n := ⟨hJ, hregion⟩
    simp only [unprojectedSource, if_pos hsupport, hweight]
  · rw [if_neg h]
    by_contra hF
    exact h (unprojectedSource_nonzero_factorSupport s N n hF)

theorem unprojectedSource_nonzero_subsetCharge (s : Shell) (N n : ℕ)
    (hF : unprojectedSource s N n ≠ 0) : indexSubsetSum (logVector n n) ≠ 0 := by
  have hs := unprojectedSource_nonzero_factorSupport s N n hF
  rw [unprojectedSource_finite_factor_formula, if_pos hs] at hF
  exact (mul_ne_zero_iff.mp hF).2

theorem unprojectedSource_composite_weightH (s : Shell) (N n : ℕ)
    (hF : unprojectedSource s N n ≠ 0) (hcomp : ¬ n.Prime) :
    WeightH (logVector n n) := by
  obtain ⟨_, hn, hrough, _, hshape⟩ := unprojectedSource_nonzero_factorSupport s N n hF
  exact logVector_weightH_of_rough_composite n hn hrough (hshape.resolve_left hcomp) hcomp

theorem unprojectedSource_nonzero_factor_count_le_seven (s : Shell) (N n : ℕ)
    (hF : unprojectedSource s N n ≠ 0) : n.primeFactorsList.length ≤ 7 := by
  by_cases hp : n.Prime
  · simp only [Nat.primeFactorsList_prime hp, List.length_singleton]
    omega
  · have hH := unprojectedSource_composite_weightH s N n hF hp
    have hcharge := unprojectedSource_nonzero_subsetCharge s N n hF
    by_contra hlen
    apply hcharge
    apply indexSubsetSum_eq_zero_of_length_ge_eight hH
    rw [logVector_length]
    omega

theorem unprojectedSource_composite_factor_count_range (s : Shell) (N n : ℕ)
    (hF : unprojectedSource s N n ≠ 0) (hcomp : ¬ n.Prime) :
    3 ≤ n.primeFactorsList.length ∧ n.primeFactorsList.length ≤ 7 := by
  have hH := unprojectedSource_composite_weightH s N n hF hcomp
  have htwo : 2 ≤ n.primeFactorsList.length := by
    simpa only [logVector_length] using hH.2.2
  have hnotTwo : n.primeFactorsList.length ≠ 2 := by
    intro hlen
    have hloglen : (logVector n n).length = 2 := by rwa [logVector_length]
    obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hloglen
    have hzero : indexSubsetSum (logVector n n) = 0 := by
      rw [hab]
      exact indexSubsetSum_two_eq_zero (by simpa only [hab] using hH)
    exact unprojectedSource_nonzero_subsetCharge s N n hF hzero
  exact ⟨by omega, unprojectedSource_nonzero_factor_count_le_seven s N n hF⟩

theorem unprojectedSource_composite_coordinates_gt_eighth (s : Shell) (N n : ℕ)
    (hF : unprojectedSource s N n ≠ 0) (hcomp : ¬ n.Prime) :
    ∀ z ∈ logVector n n, (1 / 8 : ℝ) < z := by
  intro z hz
  by_contra hsmall
  have hzero := indexSubsetSum_eq_zero_of_small_coordinate
    (unprojectedSource_composite_weightH s N n hF hcomp) ⟨z, hz, le_of_not_gt hsmall⟩
  exact unprojectedSource_nonzero_subsetCharge s N n hF hzero

theorem unprojectedSource_nonzero_factors_nodup (s : Shell) (N n : ℕ)
    (hF : unprojectedSource s N n ≠ 0) : n.primeFactorsList.Nodup :=
  (unprojectedSource_nonzero_squarefree s N n hF).nodup_primeFactorsList

theorem unprojectedSource_prime_value (s : Shell) (N n : ℕ) (hp : n.Prime)
    (hJ : shellMem s N n) : unprojectedSource s N n = Real.log n := by
  have hregion : sourceRegion s N n := Or.inl ⟨hJ, hp⟩
  have hsupport : shellMem s N n ∧ sourceRegion s N n := ⟨hJ, hregion⟩
  simp only [unprojectedSource, if_pos hsupport, integerWeight_prime hp, mul_one]

theorem unprojectedSource_prime_formula (s : Shell) (N n : ℕ) (hp : n.Prime) :
    unprojectedSource s N n = if shellMem s N n then Real.log n else 0 := by
  by_cases hJ : shellMem s N n
  · rw [if_pos hJ]
    exact unprojectedSource_prime_value s N n hp hJ
  · simp [unprojectedSource, hJ]

theorem unprojectedFactorSupport_composite_weightH (s : Shell) (N n : ℕ)
    (hs : unprojectedSourceFactorSupport s N n) (hp : ¬ n.Prime) :
    WeightH (logVector n n) := by
  obtain ⟨_, hn, hrough, _, hshape⟩ := hs
  exact logVector_weightH_of_rough_composite n hn hrough (hshape.resolve_left hp) hp

def unprojectedCompositeLoss (s : Shell) (N n : ℕ) : ℝ :=
  if unprojectedSourceFactorSupport s N n ∧ ¬ n.Prime then
    -indexSubsetSum (logVector n n) else 0

theorem unprojectedCompositeLoss_nonneg (s : Shell) (N n : ℕ) :
    0 ≤ unprojectedCompositeLoss s N n := by
  by_cases h : unprojectedSourceFactorSupport s N n ∧ ¬ n.Prime
  · rw [unprojectedCompositeLoss, if_pos h]
    exact neg_nonneg.mpr (weight_sign (unprojectedFactorSupport_composite_weightH s N n h.1 h.2))
  · simp only [unprojectedCompositeLoss, if_neg h, le_refl]

theorem unprojectedCompositeLoss_nonzero_support (s : Shell) (N n : ℕ)
    (hL : unprojectedCompositeLoss s N n ≠ 0) :
    unprojectedSourceFactorSupport s N n ∧ ¬ n.Prime := by
  by_contra h
  exact hL (by simp [unprojectedCompositeLoss, h])

theorem unprojectedCompositeLoss_of_support (s : Shell) (N n : ℕ)
    (h : unprojectedSourceFactorSupport s N n ∧ ¬ n.Prime) :
    unprojectedCompositeLoss s N n = -indexSubsetSum (logVector n n) :=
  if_pos h

theorem unprojectedCompositeLoss_nonzero_source (s : Shell) (N n : ℕ)
    (hL : unprojectedCompositeLoss s N n ≠ 0) : unprojectedSource s N n ≠ 0 := by
  have h := unprojectedCompositeLoss_nonzero_support s N n hL
  have hcharge : indexSubsetSum (logVector n n) ≠ 0 := by
    intro hz
    apply hL
    rw [unprojectedCompositeLoss_of_support s N n h, hz, neg_zero]
  have hlog : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast h.1.2.1)).ne'
  rw [unprojectedSource_finite_factor_formula, if_pos h.1]
  exact mul_ne_zero hlog hcharge

theorem unprojectedSource_eq_prime_sub_compositeLoss (s : Shell) (N n : ℕ) :
    unprojectedSource s N n =
      (if shellMem s N n ∧ n.Prime then Real.log n else 0) -
        Real.log n * unprojectedCompositeLoss s N n := by
  by_cases hp : n.Prime
  · rw [unprojectedSource_prime_formula s N n hp]
    simp [unprojectedCompositeLoss, hp]
  · have hprime : ¬ (shellMem s N n ∧ n.Prime) := fun h => hp h.2
    rw [if_neg hprime]
    by_cases hs : unprojectedSourceFactorSupport s N n
    · have hguard : unprojectedSourceFactorSupport s N n ∧ ¬ n.Prime := ⟨hs, hp⟩
      rw [unprojectedSource_finite_factor_formula, if_pos hs,
        unprojectedCompositeLoss_of_support s N n hguard]
      ring
    · have hguard : ¬ (unprojectedSourceFactorSupport s N n ∧ ¬ n.Prime) := fun h => hs h.1
      rw [unprojectedSource_finite_factor_formula, if_neg hs,
        unprojectedCompositeLoss, if_neg hguard]
      ring

theorem unprojectedSource_sum_eq_prime_sub_loss (s : Shell) (N : ℕ) (S : Finset ℕ) :
    (∑ n ∈ S, unprojectedSource s N n) =
      (∑ n ∈ S, if shellMem s N n ∧ n.Prime then Real.log n else 0) -
        ∑ n ∈ S, Real.log n * unprojectedCompositeLoss s N n := by
  simp_rw [unprojectedSource_eq_prime_sub_compositeLoss]
  rw [Finset.sum_sub_distrib]

theorem unprojectedCompositeLoss_factor_count_range (s : Shell) (N n : ℕ)
    (hL : unprojectedCompositeLoss s N n ≠ 0) :
    3 ≤ n.primeFactorsList.length ∧ n.primeFactorsList.length ≤ 7 :=
  unprojectedSource_composite_factor_count_range s N n
    (unprojectedCompositeLoss_nonzero_source s N n hL)
    (unprojectedCompositeLoss_nonzero_support s N n hL).2

theorem unprojectedCompositeLoss_coordinates_gt_eighth (s : Shell) (N n : ℕ)
    (hL : unprojectedCompositeLoss s N n ≠ 0) :
    ∀ z ∈ logVector n n, (1 / 8 : ℝ) < z :=
  unprojectedSource_composite_coordinates_gt_eighth s N n
    (unprojectedCompositeLoss_nonzero_source s N n hL)
    (unprojectedCompositeLoss_nonzero_support s N n hL).2

def unprojectedCompositeLossSupport (s : Shell) (N n : ℕ) : Prop :=
  (unprojectedSourceFactorSupport s N n ∧ ¬ n.Prime) ∧
    3 ≤ n.primeFactorsList.length ∧ n.primeFactorsList.length ≤ 7 ∧
      ∀ z ∈ logVector n n, (1 / 8 : ℝ) < z

theorem unprojectedCompositeLoss_nonzero_tight_support (s : Shell) (N n : ℕ)
    (hL : unprojectedCompositeLoss s N n ≠ 0) : unprojectedCompositeLossSupport s N n :=
  ⟨unprojectedCompositeLoss_nonzero_support s N n hL,
    (unprojectedCompositeLoss_factor_count_range s N n hL).1,
    (unprojectedCompositeLoss_factor_count_range s N n hL).2,
    unprojectedCompositeLoss_coordinates_gt_eighth s N n hL⟩

theorem unprojectedCompositeLoss_tight_formula (s : Shell) (N n : ℕ) :
    unprojectedCompositeLoss s N n = if unprojectedCompositeLossSupport s N n then
      -indexSubsetSum (logVector n n) else 0 := by
  by_cases h : unprojectedCompositeLossSupport s N n
  · rw [if_pos h]
    exact unprojectedCompositeLoss_of_support s N n h.1
  · rw [if_neg h]
    by_contra hL
    exact h (unprojectedCompositeLoss_nonzero_tight_support s N n hL)

end GoldbachChowla
