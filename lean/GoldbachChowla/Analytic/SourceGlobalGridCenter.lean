import GoldbachChowla.Analytic.FullSourcePrefixEnvelope
import GoldbachChowla.Analytic.SourceUnitPrefix

/-! The actual source's unit-sample center and full-prefix center.

Both finite maxima use the very same progression hit sum.  Their difference
is controlled by the already proved rough-source nonunit mass divided by
the actual totient.  Its modulus average has every fixed logarithmic
precision, even over all moduli up to the target.  No source BV estimate
is assumed or proved in this module.
-/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace GoldbachChowla

def unitSampleSourcePrefixDiscrepancy (F : Source) (N q y : ℕ) : ℝ :=
  fullSourceProgressionPrefix F N q y -
    (∑ n ∈ (Finset.Icc 1 y).filter (fun n => n.Coprime q), F N n) /
      (q.totient : ℝ)

def unitSampleSourcePrefixMaxError (F : Source) (N q : ℕ) : ℝ :=
  (Finset.range (N + 1)).sup' (by exact ⟨0, by simp⟩)
    (fun y => |unitSampleSourcePrefixDiscrepancy F N q y|)

theorem abs_unitSampleSourcePrefixDiscrepancy_le_max
    (F : Source) (N q y : ℕ) (hy : y ≤ N) :
    |unitSampleSourcePrefixDiscrepancy F N q y| ≤
      unitSampleSourcePrefixMaxError F N q := by
  unfold unitSampleSourcePrefixMaxError
  exact Finset.le_sup'
    (fun z : ℕ => |unitSampleSourcePrefixDiscrepancy F N q z|)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hy))

theorem unitSampleSourcePrefixMaxError_nonneg (F : Source) (N q : ℕ) :
    0 ≤ unitSampleSourcePrefixMaxError F N q :=
  (abs_nonneg _).trans
    (abs_unitSampleSourcePrefixDiscrepancy_le_max F N q 0 (Nat.zero_le N))

theorem unitSampleSourcePrefixMaxError_le_of_prefix_bound
    (F : Source) (N q : ℕ) (E : ℝ)
    (hpref : ∀ y ≤ N, |unitSampleSourcePrefixDiscrepancy F N q y| ≤ E) :
    unitSampleSourcePrefixMaxError F N q ≤ E := by
  unfold unitSampleSourcePrefixMaxError
  apply Finset.sup'_le
  intro y hy
  exact hpref y (Nat.le_of_lt_succ (Finset.mem_range.mp hy))

theorem fullSourcePrefixDiscrepancy_eq_unitSample_sub_center
    (F : Source) (N q y : ℕ) :
    fullSourcePrefixDiscrepancy F N q y =
      unitSampleSourcePrefixDiscrepancy F N q y -
        ((∑ n ∈ Finset.Icc 1 y, F N n) -
          (∑ n ∈ (Finset.Icc 1 y).filter (fun n => n.Coprime q), F N n)) /
            (q.totient : ℝ) := by
  unfold fullSourcePrefixDiscrepancy unitSampleSourcePrefixDiscrepancy
  ring

theorem actualSource_prefix_center_correction_le
    (s : Shell) (N q y : ℕ) (hy : y ≤ N) :
    |((∑ n ∈ Finset.Icc 1 y, actualSource s N n) -
      (∑ n ∈ (Finset.Icc 1 y).filter (fun n => n.Coprime q),
        actualSource s N n)) / (q.totient : ℝ)| ≤
      sourceNonunitMass s N q / (q.totient : ℝ) := by
  have hphi : |(q.totient : ℝ)| = (q.totient : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg q.totient)
  rw [abs_div, hphi]
  exact div_le_div_of_nonneg_right
    (actualSource_prefix_unit_projection_error s N q y hy)
    (Nat.cast_nonneg q.totient)

theorem actualSource_fullPrefixMaxError_le_unitSample
    (s : Shell) (N q : ℕ) :
    fullSourcePrefixMaxError (actualSource s) N q ≤
      unitSampleSourcePrefixMaxError (actualSource s) N q +
        sourceNonunitMass s N q / (q.totient : ℝ) := by
  apply fullSourcePrefixMaxError_le_of_prefix_bound
  intro y hy
  rw [fullSourcePrefixDiscrepancy_eq_unitSample_sub_center]
  exact (abs_sub _ _).trans (add_le_add
    (abs_unitSampleSourcePrefixDiscrepancy_le_max _ N q y hy)
    (actualSource_prefix_center_correction_le s N q y hy))

theorem actualSource_unitSamplePrefixMaxError_le_full
    (s : Shell) (N q : ℕ) :
    unitSampleSourcePrefixMaxError (actualSource s) N q ≤
      fullSourcePrefixMaxError (actualSource s) N q +
        sourceNonunitMass s N q / (q.totient : ℝ) := by
  apply unitSampleSourcePrefixMaxError_le_of_prefix_bound
  intro y hy
  have heq : unitSampleSourcePrefixDiscrepancy (actualSource s) N q y =
      fullSourcePrefixDiscrepancy (actualSource s) N q y +
        ((∑ n ∈ Finset.Icc 1 y, actualSource s N n) -
          (∑ n ∈ (Finset.Icc 1 y).filter (fun n => n.Coprime q),
            actualSource s N n)) / (q.totient : ℝ) := by
    rw [fullSourcePrefixDiscrepancy_eq_unitSample_sub_center]
    ring
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_fullSourcePrefixDiscrepancy_le_max _ N q y hy)
    (actualSource_prefix_center_correction_le s N q y hy))

theorem actualSource_prefixMax_centers_abs_sub_le
    (s : Shell) (N q : ℕ) :
    |fullSourcePrefixMaxError (actualSource s) N q -
      unitSampleSourcePrefixMaxError (actualSource s) N q| ≤
        sourceNonunitMass s N q / (q.totient : ℝ) := by
  have hf := actualSource_fullPrefixMaxError_le_unitSample s N q
  have hu := actualSource_unitSamplePrefixMaxError_le_full s N q
  apply abs_le.mpr
  constructor <;> linarith

/-- A local totient/divisor estimate suffices for the center transfer;
no character-sieve estimate is needed for this harmonic loss. -/
theorem sourceGlobalGrid_inv_totient_sum_le (N : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) :
    (∑ q ∈ S, 1 / (q.totient : ℝ)) ≤ (1 + Real.log (N : ℝ)) ^ 2 := by
  have hpoint : ∀ q ∈ S, 1 / (q.totient : ℝ) ≤
      (q.divisors.card : ℝ) / (q : ℝ) := by
    intro q hq
    have hqpos := (Finset.mem_Icc.mp (hS hq)).1
    have hqr : (0 : ℝ) < q := by exact_mod_cast hqpos
    have hphi : (0 : ℝ) < q.totient := by
      exact_mod_cast Nat.totient_pos.mpr hqpos
    calc
      _ = ((q : ℝ) / (q.totient : ℝ)) / (q : ℝ) := by
        field_simp [hqr.ne', hphi.ne']
      _ ≤ _ := div_le_div_of_nonneg_right
        (totient_ratio_le_divisorCount q) hqr.le
  calc
    _ ≤ ∑ q ∈ S, (q.divisors.card : ℝ) / (q : ℝ) := Finset.sum_le_sum hpoint
    _ ≤ ∑ q ∈ Finset.Icc 1 N, (q.divisors.card : ℝ) / (q : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS (fun q _ _ => by positivity)
    _ ≤ (realHarmonic N) ^ 2 := divisorCountAF_reciprocal_sum_le N
    _ ≤ _ := by
      apply pow_le_pow_left₀ (realHarmonic_nonneg N)
      rw [realHarmonic_eq]
      exact harmonic_le_one_add_log N

/-- The center correction is uniformly negligible after the modulus sum,
even for an arbitrary subset of all moduli up to `N`.  The precision paid
for the already proved nonunit mass absorbs the two harmonic powers. -/
theorem actualSource_prefix_center_average_log_precision (s : Shell) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ,
      S ⊆ Finset.Icc 1 N →
      (∑ q ∈ S, sourceNonunitMass s N q / (q.totient : ℝ)) ≤
        C * N / (Real.log N) ^ A := by
  obtain ⟨C, hC, hmass⟩ := sourceNonunitMass_log_precision s ((A + 2 : ℕ) : ℝ)
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨4 * C, by positivity, ?_⟩
  filter_upwards [hmass, hlog.eventually_ge_atTop 1] with N hN hL
  intro S hS
  let L : ℝ := Real.log (N : ℝ)
  change 1 ≤ L at hL
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hE : 0 ≤ C * N / L ^ (A + 2) := by positivity
  have hrow : ∀ q ∈ S, sourceNonunitMass s N q / (q.totient : ℝ) ≤
      (C * N / L ^ (A + 2)) * (1 / (q.totient : ℝ)) := by
    intro q hq
    have hqrange := Finset.mem_Icc.mp (hS hq)
    have hh : sourceNonunitMass s N q ≤ C * N / L ^ (A + 2) := by
      simpa only [Real.rpow_natCast] using hN q hqrange.1 hqrange.2
    simpa only [div_eq_mul_inv, one_mul] using
      div_le_div_of_nonneg_right hh (Nat.cast_nonneg q.totient)
  have hpoly : (1 + L) ^ 2 ≤ 4 * L ^ 2 := by
    nlinarith only [hL, sq_nonneg (L - 1)]
  calc
    _ ≤ ∑ q ∈ S, (C * N / L ^ (A + 2)) * (1 / (q.totient : ℝ)) :=
      Finset.sum_le_sum hrow
    _ = (C * N / L ^ (A + 2)) * (∑ q ∈ S, 1 / (q.totient : ℝ)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (C * N / L ^ (A + 2)) * (1 + L) ^ 2 :=
      mul_le_mul_of_nonneg_left (sourceGlobalGrid_inv_totient_sum_le N S hS) hE
    _ ≤ (C * N / L ^ (A + 2)) * (4 * L ^ 2) :=
      mul_le_mul_of_nonneg_left hpoly hE
    _ = (4 * C) * N / L ^ A := by
      rw [pow_add]
      field_simp [hLp.ne']

theorem actualSource_prefixMax_centers_average_log_precision (s : Shell) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ,
      S ⊆ Finset.Icc 1 N →
      (∑ q ∈ S, |fullSourcePrefixMaxError (actualSource s) N q -
        unitSampleSourcePrefixMaxError (actualSource s) N q|) ≤
          C * N / (Real.log N) ^ A := by
  obtain ⟨C, hC, hbound⟩ := actualSource_prefix_center_average_log_precision s A
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with N hN
  intro S hS
  exact (Finset.sum_le_sum (fun q _ =>
    actualSource_prefixMax_centers_abs_sub_le s N q)).trans (hN S hS)

end GoldbachChowla
