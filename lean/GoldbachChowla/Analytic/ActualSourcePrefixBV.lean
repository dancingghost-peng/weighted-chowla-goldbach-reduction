import GoldbachChowla.Analytic.SourceActualGridAverage
import GoldbachChowla.Analytic.SourcePrimeBranchBV
import GoldbachChowla.Analytic.SourcePrefixLogWeight

/-! The actual signed weighted source: unconditional maximal-prefix BV.
The shell, logarithm, target-unit masks and original unit-sample center
are literal. The reflected-correlation budget is not used in this
ordinary distribution theorem. -/

set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace GoldbachChowla

def sourceActualPrimeShellCoefficient (s : Shell) : Source :=
  fun N n => if shellMem s N n then sourceUnitPrimeIndicator N n else 0

theorem actualSource_eq_log_prime_add_composite (s : Shell) :
    actualSource s = fun N n =>
      sourceActualPrimeShellCoefficient s N n * Real.log n +
        sourceActualCompositeCoefficient s N n * Real.log n := by
  funext N n
  rw [sourceActualCompositeCoefficient_source_identity]
  unfold sourceActualPrimeShellCoefficient sourceUnitPrimeIndicator
  by_cases hu : n.Coprime N <;> by_cases hj : shellMem s N n <;>
    by_cases hp : n.Prime <;> simp [hu, hj, hp] <;> ring

theorem actualSource_prefixMax_le_prime_composite (s : Shell) (N q : ℕ) :
    unitSampleSourcePrefixMaxError (actualSource s) N q ≤
      4 * Real.log N * unitSampleSourcePrefixMaxError sourceUnitPrimeIndicator N q +
        2 * Real.log N * unitSampleSourcePrefixMaxError (sourceActualCompositeCoefficient s) N q := by
  rw [actualSource_eq_log_prime_add_composite]
  apply (unitSampleSourcePrefixMaxError_add_le
    (fun N n => sourceActualPrimeShellCoefficient s N n * Real.log n)
    (fun N n => sourceActualCompositeCoefficient s N n * Real.log n) N q).trans
  have hprimeLog := unitSampleSourcePrefixMaxError_log_weight_le
    (sourceActualPrimeShellCoefficient s) N q
  have hprimeShell := unitSampleSourcePrefixMaxError_shell_le sourceUnitPrimeIndicator s N q
  change unitSampleSourcePrefixMaxError (sourceActualPrimeShellCoefficient s) N q ≤ _ at hprimeShell
  have hcompLog := unitSampleSourcePrefixMaxError_log_weight_le
    (sourceActualCompositeCoefficient s) N q
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hpaid := mul_le_mul_of_nonneg_right hprimeShell
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hL)
  nlinarith

theorem sourcePrefixBV_cutoff_mono (N Q : ℕ) (a b : ℝ) (hab : a ≤ b)
    (hL : 1 ≤ Real.log (N : ℝ))
    (hQ : (Q : ℝ) ≤ Real.sqrt N/(Real.log N)^b) :
    (Q : ℝ) ≤ Real.sqrt N/(Real.log N)^a := by
  have hLp : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hL
  exact hQ.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
    (Real.rpow_pos_of_pos hLp a) (Real.rpow_le_rpow_of_exponent_le hL hab))

/-- All ordinary analytic obligations of the original unit-sample
maximal-prefix source distribution are discharged. -/
theorem actualUnitSamplePrefixBV_unconditional (s : Shell) : ActualUnitSamplePrefixBV s := by
  intro A
  let p := A+1
  let D := A+4
  let g := p+7*(D+1)+10
  obtain ⟨bp, hbp, Cp, hCp, hprime⟩ := sourceUnitPrimeIndicator_prefixBV p
  obtain ⟨Cc, hCc, hcomp⟩ := sourceActualCompositeCoefficient_prefixBV_nat s p D
    (by dsimp [p, D]; omega)
  let b : ℝ := max bp (g : ℝ)
  have hb : 0 ≤ b := hbp.trans (le_max_left _ _)
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨b, hb, 4*Cp+2*Cc, by positivity, ?_⟩
  filter_upwards [hprime, hcomp, hlog.eventually_ge_atTop 1] with N hp hc hL
  intro _heven Q hQ
  have hLp : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hL
  have hQP := sourcePrefixBV_cutoff_mono N Q bp b (le_max_left _ _) hL hQ
  have hQC : (Q : ℝ) ≤ Real.sqrt N/(Real.log N)^g := by
    simpa only [Real.rpow_natCast] using
      sourcePrefixBV_cutoff_mono N Q (g : ℝ) b (le_max_right _ _) hL hQ
  have hP := hp Q hQP
  have hC := hc Q hQC
  let S := (Finset.Icc 1 Q).filter (fun q => q.Coprime N)
  change (∑ q ∈ S, unitSampleSourcePrefixMaxError (actualSource s) N q) ≤ _
  calc
    _ ≤ ∑ q ∈ S, (4*Real.log N*unitSampleSourcePrefixMaxError sourceUnitPrimeIndicator N q +
        2*Real.log N*unitSampleSourcePrefixMaxError (sourceActualCompositeCoefficient s) N q) :=
      Finset.sum_le_sum (fun q hq => actualSource_prefixMax_le_prime_composite s N q)
    _ = 4*Real.log N*(∑ q ∈ S, unitSampleSourcePrefixMaxError sourceUnitPrimeIndicator N q) +
        2*Real.log N*(∑ q ∈ S,
          unitSampleSourcePrefixMaxError (sourceActualCompositeCoefficient s) N q) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 4*Real.log N*(Cp*N/(Real.log N)^p) +
        2*Real.log N*(Cc*N/(Real.log N)^p) :=
      add_le_add (mul_le_mul_of_nonneg_left hP (by positivity))
        (mul_le_mul_of_nonneg_left hC (by positivity))
    _ = (4*Cp+2*Cc)*N/(Real.log N)^A := by
      dsimp [p]
      rw [pow_succ]
      field_simp [hLp.ne'] <;> ring

theorem actualFullPrefixBV_unconditional (s : Shell) : ActualFullPrefixBV s :=
  actualFullPrefixBV_of_unitSamplePrefixBV s (actualUnitSamplePrefixBV_unconditional s)

end GoldbachChowla
