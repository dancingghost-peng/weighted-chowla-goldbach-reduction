import GoldbachChowla.Analytic.ActualPrefixEnvelope
import GoldbachChowla.Source.FiniteMass
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! Literal full-source prefix discrepancies and their finite maximum.
The elementary envelope is centered at the actual source prefix, with no
density profile or distribution hypothesis. The existing progression count
and actual progression bound are reused after exact endpoint conversion. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

def fullSourceProgressionPrefix (F : Source) (N q y : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 y).filter (fun n => q ∣ N - n), F N n

def fullSourcePrefixDiscrepancy (F : Source) (N q y : ℕ) : ℝ :=
  fullSourceProgressionPrefix F N q y -
    (∑ n ∈ Finset.Icc 1 y, F N n) / (q.totient : ℝ)

def fullSourcePrefixMaxError (F : Source) (N q : ℕ) : ℝ :=
  (Finset.range (N + 1)).sup' (by exact ⟨0, by simp⟩)
    (fun y => |fullSourcePrefixDiscrepancy F N q y|)

theorem abs_fullSourcePrefixDiscrepancy_le_max (F : Source) (N q y : ℕ) (hy : y ≤ N) :
    |fullSourcePrefixDiscrepancy F N q y| ≤ fullSourcePrefixMaxError F N q := by
  unfold fullSourcePrefixMaxError
  exact Finset.le_sup'
    (fun z : ℕ => |fullSourcePrefixDiscrepancy F N q z|)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hy))

theorem fullSourcePrefixMaxError_nonneg (F : Source) (N q : ℕ) :
    0 ≤ fullSourcePrefixMaxError F N q :=
  (abs_nonneg _).trans (abs_fullSourcePrefixDiscrepancy_le_max F N q 0 (Nat.zero_le N))

theorem fullSourcePrefixMaxError_le_of_prefix_bound (F : Source) (N q : ℕ) (E : ℝ)
    (hpref : ∀ y ≤ N, |fullSourcePrefixDiscrepancy F N q y| ≤ E) :
    fullSourcePrefixMaxError F N q ≤ E := by
  unfold fullSourcePrefixMaxError
  apply Finset.sup'_le
  intro y hy
  exact hpref y (Nat.le_of_lt_succ (Finset.mem_range.mp hy))

theorem actualSource_target_eq_zero (s : Shell) (N : ℕ) : actualSource s N N = 0 := by
  apply actualSource_eq_zero_of_not_shell
  intro hshell
  by_cases hN : N = 0
  · subst N
    exact (lt_irrefl (0 : ℝ)) (by simpa only [shellMem, Nat.cast_zero, mul_zero] using hshell.1)
  · exact (Nat.lt_irrefl N) (shellMem_lt_target s (Nat.pos_of_ne_zero hN) hshell)

theorem actualSource_prefix_restrict_target (s : Shell) (N y : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (hy : y ≤ N) :
    (∑ n ∈ (Finset.Icc 1 y).filter P, actualSource s N n) =
      ∑ n ∈ (Finset.Ico 1 N).filter (fun n => n ≤ y ∧ P n), actualSource s N n := by
  symm
  apply Finset.sum_subset
  · intro n hn
    obtain ⟨hnrange, hny, hP⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hnrange).1, hny⟩, hP⟩
  · intro n hn hnot
    obtain ⟨hnrange, hP⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hny⟩ := Finset.mem_Icc.mp hnrange
    have hnN : n ≤ N := hny.trans hy
    have hneq : n = N := by
      by_contra hne
      have hnlt : n < N := by omega
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hn1, hnlt⟩, hny, hP⟩)
    subst n
    exact actualSource_target_eq_zero s N

theorem actualSource_fullProgressionPrefix_eq (s : Shell) (N q y : ℕ) (hy : y ≤ N) :
    fullSourceProgressionPrefix (actualSource s) N q y = actualSourceProgressionPrefix s N q y := by
  unfold fullSourceProgressionPrefix actualSourceProgressionPrefix
  have hset :
      (Finset.Ico 1 N).filter (fun n => n ≤ y ∧ q ∣ N - n) =
        (Finset.Ico 1 N).filter (fun n => n ≤ y ∧ Nat.ModEq q n N) := by
    apply Finset.filter_congr
    intro n hn
    rw [Nat.modEq_iff_dvd' (Finset.mem_Ico.mp hn).2.le]
  calc
    _ = ∑ n ∈ (Finset.Ico 1 N).filter (fun n => n ≤ y ∧ q ∣ N - n),
        actualSource s N n :=
      actualSource_prefix_restrict_target s N y (fun n => q ∣ N - n) hy
    _ = _ := by rw [hset]

theorem actualSource_fullProgressionPrefix_abs_le (s : Shell) (N q y : ℕ) (hy : y ≤ N) :
    |fullSourceProgressionPrefix (actualSource s) N q y| ≤
      ((N : ℝ) / (q : ℝ) + 1) * Real.log N * sourceUniformConstant := by
  rw [actualSource_fullProgressionPrefix_eq s N q y hy]
  simpa only [sourceUniformConstant] using actualSourceProgressionPrefix_abs_le s N q y

theorem actualSource_fullPrefix_abs_le (s : Shell) (N y : ℕ) (hy : y ≤ N) :
    |∑ n ∈ Finset.Icc 1 y, actualSource s N n| ≤
      sourceUniformConstant * (N : ℝ) * Real.log N := by
  have heq : (∑ n ∈ Finset.Icc 1 y, actualSource s N n) =
      ∑ n ∈ (Finset.Ico 1 N).filter (fun n => n ≤ y), actualSource s N n := by
    simpa only [Finset.filter_true, and_true] using
      actualSource_prefix_restrict_target s N y (fun _ => True) hy
  rw [heq]
  calc
    _ ≤ ∑ n ∈ (Finset.Ico 1 N).filter (fun n => n ≤ y), |actualSource s N n| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ sourceL1 (actualSource s) N := by
      unfold sourceL1
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun n _ _ => abs_nonneg _)
    _ ≤ _ := actualSource_sourceL1_le s N

def fullSourceEnvelopeConstant : ℝ := 3 * sourceUniformConstant

theorem fullSourceEnvelopeConstant_pos : 0 < fullSourceEnvelopeConstant :=
  mul_pos (by norm_num) sourceUniformConstant_pos

theorem actualSource_fullPrefixDiscrepancy_le_divisor_envelope
    (s : Shell) (N q y : ℕ) (hq : 0 < q) (hqN : q ≤ N) (hy : y ≤ N) :
    |fullSourcePrefixDiscrepancy (actualSource s) N q y| ≤
      fullSourceEnvelopeConstant * (N : ℝ) * Real.log N * (q.divisors.card : ℝ) / (q : ℝ) := by
  let X : ℝ := (N : ℝ) / (q : ℝ)
  let T : ℝ := q.divisors.card
  have hC : 0 ≤ sourceUniformConstant := sourceUniformConstant_pos.le
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hphi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hX : 1 ≤ X := (one_le_div hqR).mpr (by exact_mod_cast hqN)
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hT : 1 ≤ T := by
    have hmem : 1 ∈ q.divisors := Nat.mem_divisors.mpr ⟨one_dvd q, hq.ne'⟩
    have hnat : 1 ≤ q.divisors.card := Finset.card_pos.mpr ⟨1, hmem⟩
    dsimp only [T]
    exact_mod_cast hnat
  have hAP : |fullSourceProgressionPrefix (actualSource s) N q y| ≤
      (2 * X * Real.log N * sourceUniformConstant) * T := by
    calc
      _ ≤ (X + 1) * Real.log N * sourceUniformConstant :=
        actualSource_fullProgressionPrefix_abs_le s N q y hy
      _ ≤ 2 * X * Real.log N * sourceUniformConstant := by
        have hsum : X + 1 ≤ 2 * X := by linarith
        have hh := mul_le_mul_of_nonneg_right hsum (mul_nonneg hL hC)
        nlinarith only [hh]
      _ ≤ _ := le_mul_of_one_le_right
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hX0) hL) hC) hT
  have hcenter : |(∑ n ∈ Finset.Icc 1 y, actualSource s N n) / (q.totient : ℝ)| ≤
      (sourceUniformConstant * X * Real.log N) * T := by
    rw [abs_div, abs_of_pos hphi]
    calc
      _ ≤ (sourceUniformConstant * (N : ℝ) * Real.log N) / (q.totient : ℝ) :=
        div_le_div_of_nonneg_right (actualSource_fullPrefix_abs_le s N y hy) hphi.le
      _ = (sourceUniformConstant * X * Real.log N) * ((q : ℝ) / (q.totient : ℝ)) := by
        dsimp only [X]
        field_simp [hqR.ne', hphi.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (totient_ratio_le_divisorCount q)
        (mul_nonneg (mul_nonneg hC hX0) hL)
  unfold fullSourcePrefixDiscrepancy
  calc
    _ ≤ |fullSourceProgressionPrefix (actualSource s) N q y| +
        |(∑ n ∈ Finset.Icc 1 y, actualSource s N n) / (q.totient : ℝ)| := abs_sub _ _
    _ ≤ (2 * X * Real.log N * sourceUniformConstant) * T +
        (sourceUniformConstant * X * Real.log N) * T := add_le_add hAP hcenter
    _ = _ := by dsimp only [fullSourceEnvelopeConstant, X, T]; ring

theorem actualSource_fullPrefixMaxError_le_divisor_envelope
    (s : Shell) (N q : ℕ) (hq : 0 < q) (hqN : q ≤ N) :
    fullSourcePrefixMaxError (actualSource s) N q ≤
      fullSourceEnvelopeConstant * (N : ℝ) * Real.log N * (q.divisors.card : ℝ) / (q : ℝ) := by
  apply fullSourcePrefixMaxError_le_of_prefix_bound
  intro y hy
  exact actualSource_fullPrefixDiscrepancy_le_divisor_envelope s N q y hq hqN hy

end GoldbachChowla
