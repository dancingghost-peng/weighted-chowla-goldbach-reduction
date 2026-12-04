import GoldbachChowla.Analytic.CommonCoefficientUniform
import GoldbachChowla.Analytic.DiscreteTailMain
import GoldbachChowla.Analytic.DiscreteTailRange
import GoldbachChowla.Source.FiniteMass
import Mathlib.Tactic

/-! The actual common-coefficient estimate evaluates the discrete main
term against the actual source. Its main term is singularSeries times
plainMass, with no source-profile or reflected-center assumption. -/

set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Topology

namespace GoldbachChowla

theorem actualSource_discreteTailMain_log_precision (s : Shell) (c B0 : ℕ) (P : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N →
      |discreteTailMain (actualSource s) (cutoff c N) N (commonTruncation B0 N) -
        singularSeries N * plainMass (actualSource s) N| ≤
          C * N / (Real.log (N : ℝ)) ^ P := by
  obtain ⟨C, hC, hcoeff⟩ := commonCoefficientUniform_log_precision B0 (P + 2)
  have hsource : 0 < sourceUniformConstant := sourceUniformConstant_pos
  refine ⟨2 * sourceUniformConstant * C, by positivity, ?_⟩
  filter_upwards [hcoeff, actualSource_complementary_cutoff_range s c,
    eventually_ge_atTop (3 : ℕ)] with N hc hr hN
  intro heven
  let L : ℝ := Real.log (N : ℝ)
  let E : ℝ := C / L ^ (P + 2)
  have hL : 1 ≤ L := (logt_gt_one (show (3 : ℝ) ≤ N by exact_mod_cast hN)).le
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hK : 0 < cutoff c N := cutoff_pos_of_two_le c N (by omega)
  have hpoint (n : ℕ) (hn : n ∈ Finset.Ico 1 N) :
      |actualSource s N n *
        (Real.log ((N - n : ℕ) : ℝ) *
            commonPartialMass N (commonTruncation B0 N) ((N - n) / cutoff c N) +
          commonPartialLog N (commonTruncation B0 N) ((N - n) / cutoff c N) -
            singularSeries N)| ≤ |actualSource s N n| * (2 * L * E) := by
    by_cases hF : actualSource s N n = 0
    · simp [hF]
    have hy := hr n hn hF
    have hh := hc ((N - n) / cutoff c N) hy.1 hy.2 heven
    change |commonPartialMass N (commonTruncation B0 N) ((N - n) / cutoff c N)| ≤ E ∧
      |commonPartialLog N (commonTruncation B0 N) ((N - n) / cutoff c N) -
        singularSeries N| ≤ E at hh
    have hmpos : (0 : ℝ) < (N - n : ℕ) := by
      exact_mod_cast Nat.sub_pos_of_lt (Finset.mem_Ico.mp hn).2
    have hlogm0 : 0 ≤ Real.log ((N - n : ℕ) : ℝ) := Real.log_natCast_nonneg _
    have hlogm : Real.log ((N - n : ℕ) : ℝ) ≤ L :=
      Real.log_le_log hmpos (by exact_mod_cast Nat.sub_le N n)
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc
      _ = |Real.log ((N - n : ℕ) : ℝ) *
            commonPartialMass N (commonTruncation B0 N) ((N - n) / cutoff c N) +
          (commonPartialLog N (commonTruncation B0 N) ((N - n) / cutoff c N) -
            singularSeries N)| := by congr 1; ring
      _ ≤ |Real.log ((N - n : ℕ) : ℝ) *
            commonPartialMass N (commonTruncation B0 N) ((N - n) / cutoff c N)| +
          |commonPartialLog N (commonTruncation B0 N) ((N - n) / cutoff c N) -
            singularSeries N| := abs_add_le _ _
      _ = Real.log ((N - n : ℕ) : ℝ) *
            |commonPartialMass N (commonTruncation B0 N) ((N - n) / cutoff c N)| +
          |commonPartialLog N (commonTruncation B0 N) ((N - n) / cutoff c N) -
            singularSeries N| := by rw [abs_mul, abs_of_nonneg hlogm0]
      _ ≤ L * E + E :=
        add_le_add (mul_le_mul hlogm hh.1 (abs_nonneg _) hLpos.le) hh.2
      _ ≤ 2 * L * E := by
        have hh := mul_nonneg hE (sub_nonneg.mpr hL)
        nlinarith only [hh]
  have heq :
      discreteTailMain (actualSource s) (cutoff c N) N (commonTruncation B0 N) -
        singularSeries N * plainMass (actualSource s) N =
      ∑ n ∈ Finset.Ico 1 N, actualSource s N n *
        (Real.log ((N - n : ℕ) : ℝ) *
            commonPartialMass N (commonTruncation B0 N) ((N - n) / cutoff c N) +
          commonPartialLog N (commonTruncation B0 N) ((N - n) / cutoff c N) -
            singularSeries N) := by
    rw [discreteTailMain_eq_partial_sums _ _ _ _ hK]
    unfold plainMass
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [heq]
  calc
    _ ≤ ∑ n ∈ Finset.Ico 1 N,
        |actualSource s N n *
          (Real.log ((N - n : ℕ) : ℝ) *
              commonPartialMass N (commonTruncation B0 N) ((N - n) / cutoff c N) +
            commonPartialLog N (commonTruncation B0 N) ((N - n) / cutoff c N) -
              singularSeries N)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Ico 1 N, |actualSource s N n| * (2 * L * E) :=
      Finset.sum_le_sum hpoint
    _ = sourceL1 (actualSource s) N * (2 * L * E) := by
      rw [← Finset.sum_mul]
      rfl
    _ ≤ (sourceUniformConstant * (N : ℝ) * L) * (2 * L * E) :=
      mul_le_mul_of_nonneg_right (actualSource_sourceL1_le s N) (by positivity)
    _ = (2 * sourceUniformConstant * C) * (N : ℝ) / L ^ P := by
      have hpow : L ^ (P + 2) = L ^ P * L ^ 2 := by
        rw [Real.rpow_add hLpos, Real.rpow_two]
      have hLP : 0 < L ^ P := Real.rpow_pos_of_pos hLpos P
      dsimp only [E]
      rw [hpow]
      field_simp [hLpos.ne', hLP.ne']
      <;> ring

end GoldbachChowla
