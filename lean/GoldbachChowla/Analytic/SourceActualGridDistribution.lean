import GoldbachChowla.Analytic.SourceActualGridRectangles
import GoldbachChowla.Analytic.SourceActualBoundaryMass
import GoldbachChowla.Analytic.SourceFiniteGridEnvelope

/-! Finite distribution assembly for the actual source. Good labels are
fixed full-tuple labels; the bad residual is dominated by the positive
merged union. All errors use the original unit-sample prefix center. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

def sourceActualGridGoodRectangleSource (s : Shell) (D : ℕ) : Source :=
  fun N n => ∑ r ∈ Finset.Icc 2 6, ∑ t ∈ sourceActualGridGoodBoxes s N D r,
    sourcePrimeGridCellCoefficient N D r t * sourceActualGridRectangleSource D r t N n

def sourceActualGridGoodShellSource (s : Shell) (D : ℕ) : Source :=
  fun N n => if shellMem s N n then sourceActualGridGoodRectangleSource s D N n else 0

def sourceActualGridGoodError (s : Shell) (N D q : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 2 6, sourceActivePrimeGridCommonError N D r
    (sourceActualGridGoodBoxes s N D r) (sourcePrimeGridCellCoefficient N D r)
    (fun _ x => ∀ i, (x i).Coprime N) q

def sourceActualGridBadError (s : Shell) (N D q : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 2 6, sourceActivePrimeGridCommonError N D r
    (sourceActualGridBadBoxes s N D r) (fun _ => 512)
    (fun _ x => ∀ i, (x i).Coprime N) q

theorem sourcePrimeGridCellCoefficient_abs_le_uniform (N D r : ℕ)
    (t : Fin (r+1) → ℕ) (hr : r ∈ Finset.Icc 2 6) :
    |sourcePrimeGridCellCoefficient N D r t| ≤ 512 := by
  have hpow : (2 : ℝ)^(r+1) ≤ 2^7 :=
    pow_le_pow_right₀ (by norm_num) (by have := (Finset.mem_Icc.mp hr).2; omega)
  have hbound := sourcePrimeGridCellCoefficient_abs_le N D r t
  norm_num at hpow
  nlinarith

theorem sourceActualGridRectangleFamily_prefixMax_le (N D r q : ℕ)
    (T : Finset (Fin (r+1) → ℕ)) (c : (Fin (r+1) → ℕ) → ℝ)
    (hq : 0 < q) (hcop : q.Coprime N) :
    unitSampleSourcePrefixMaxError
      (fun M n => ∑ t ∈ T, c t * sourceActualGridRectangleSource D r t M n) N q ≤
        sourceActivePrimeGridCommonError N D r T c
          (fun _ x => ∀ i, (x i).Coprime N) q := by
  apply (unitSampleSourcePrefixMaxError_weighted_sum_le T c
    (fun t => sourceActualGridRectangleSource D r t) N q).trans
  apply Finset.sum_le_sum
  intro t ht
  exact mul_le_mul_of_nonneg_left
    (sourceActualGridRectangleSource_prefixMax_le N D r q t hq hcop) (abs_nonneg _)

theorem sourceActualGridGoodRectangleSource_eq_coefficient (s : Shell) (N D n : ℕ) :
    sourceActualGridGoodRectangleSource s D N n =
      if n.Coprime N then sourceActualGridGoodCoefficient s N D n else 0 := by
  unfold sourceActualGridGoodRectangleSource sourceActualGridGoodCoefficient
  simp_rw [sourceActualGridRectangleSource_eq_positive_fiber]
  by_cases hu : n.Coprime N <;> simp [hu]

theorem sourceActualBoundaryPositiveEnvelope_eq_rectangles (s : Shell) (N D n : ℕ)
    (hN : 2 ≤ N) :
    sourceActualBoundaryPositiveEnvelope s D N n =
      ∑ r ∈ Finset.Icc 2 6, ∑ t ∈ sourceActualGridBadBoxes s N D r,
        (512 : ℝ) * sourceActualGridRectangleSource D r t N n := by
  unfold sourceActualBoundaryPositiveEnvelope
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [sourceActualGridBadPositiveFiber_eq_sum_bad s N D r n hN]
  simp_rw [sourceActualGridRectangleSource_eq_positive_fiber]
  by_cases hu : n.Coprime N <;> simp [hu, Finset.mul_sum]

theorem sourceActualGridGoodRectangleSource_prefixMax_le (s : Shell) (N D q : ℕ)
    (hq : 0 < q) (hcop : q.Coprime N) :
    unitSampleSourcePrefixMaxError (sourceActualGridGoodRectangleSource s D) N q ≤
      sourceActualGridGoodError s N D q := by
  let G : ℕ → Source := fun r M n => ∑ t ∈ sourceActualGridGoodBoxes s N D r,
    sourcePrimeGridCellCoefficient N D r t * sourceActualGridRectangleSource D r t M n
  rw [unitSampleSourcePrefixMaxError_congr_at_target (sourceActualGridGoodRectangleSource s D)
    (fun M n => ∑ r ∈ Finset.Icc 2 6, G r M n) N q (fun n => rfl)]
  have houter := unitSampleSourcePrefixMaxError_weighted_sum_le
    (Finset.Icc 2 6) (fun _ => (1 : ℝ)) G N q
  simp only [one_mul, abs_one] at houter
  apply houter.trans
  apply Finset.sum_le_sum
  intro r hr
  exact sourceActualGridRectangleFamily_prefixMax_le N D r q _ _ hq hcop

theorem sourceActualBoundaryPositiveEnvelope_prefixMax_le (s : Shell) (N D q : ℕ)
    (hN : 2 ≤ N) (hq : 0 < q) (hcop : q.Coprime N) :
    unitSampleSourcePrefixMaxError (sourceActualBoundaryPositiveEnvelope s D) N q ≤
      sourceActualGridBadError s N D q := by
  let G : ℕ → Source := fun r M n => ∑ t ∈ sourceActualGridBadBoxes s N D r,
    (512 : ℝ) * sourceActualGridRectangleSource D r t M n
  rw [unitSampleSourcePrefixMaxError_congr_at_target (sourceActualBoundaryPositiveEnvelope s D)
    (fun M n => ∑ r ∈ Finset.Icc 2 6, G r M n) N q
      (fun n => sourceActualBoundaryPositiveEnvelope_eq_rectangles s N D n hN)]
  have houter := unitSampleSourcePrefixMaxError_weighted_sum_le
    (Finset.Icc 2 6) (fun _ => (1 : ℝ)) G N q
  simp only [one_mul, abs_one] at houter
  apply houter.trans
  apply Finset.sum_le_sum
  intro r hr
  exact sourceActualGridRectangleFamily_prefixMax_le N D r q _ _ hq hcop

theorem sourceActualCompositeCoefficient_good_approximation (s : Shell) (N D n : ℕ)
    (hN : 2 ≤ N) :
    |sourceActualCompositeCoefficient s N n - sourceActualGridGoodShellSource s D N n| ≤
      sourceActualBoundaryPositiveEnvelope s D N n := by
  have hbound : |sourceActualGridBadCoefficient s N D n| ≤
      512 * ∑ r ∈ Finset.Icc 2 6, sourceActualGridBadPositiveFiber s N D r n := by
    apply (sourceActualGridBadCoefficient_abs_le s N D n).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    have hpow : (2 : ℝ)^(r+1) ≤ 2^7 :=
      pow_le_pow_right₀ (by norm_num) (by have := (Finset.mem_Icc.mp hr).2; omega)
    have hc : (2 : ℝ)^(r+1)*(16/5) ≤ 512 := by norm_num at hpow; nlinarith
    exact mul_le_mul_of_nonneg_right hc (sourceActualGridBadPositiveFiber_nonneg s N D r n)
  unfold sourceActualCompositeCoefficient sourceActualGridGoodShellSource
  rw [sourceCompositeCoefficient_eq_good_add_bad_grid s N D n hN,
    sourceActualGridGoodRectangleSource_eq_coefficient]
  by_cases hu : n.Coprime N
  · rw [ite_eq_left hu, ite_eq_left hu]
    by_cases hj : shellMem s N n
    · rw [ite_eq_left hj, ite_eq_left hj]
      have hid : sourceActualGridGoodCoefficient s N D n + sourceActualGridBadCoefficient s N D n -
          sourceActualGridGoodCoefficient s N D n = sourceActualGridBadCoefficient s N D n := by ring
      rw [hid]
      have hB : sourceActualBoundaryPositiveEnvelope s D N n =
          512 * ∑ r ∈ Finset.Icc 2 6, sourceActualGridBadPositiveFiber s N D r n := by
        unfold sourceActualBoundaryPositiveEnvelope
        congr 1
        apply Finset.sum_congr rfl
        intro r hr
        exact ite_eq_left hu
      rw [hB]
      exact hbound
    · rw [ite_eq_right hj, ite_eq_right hj]
      simp only [sub_self, abs_zero]
      exact sourceActualBoundaryPositiveEnvelope_nonneg s D N n
  · rw [ite_eq_right hu, ite_eq_right hu]
    simp only [ite_self, sub_self, abs_zero]
    exact sourceActualBoundaryPositiveEnvelope_nonneg s D N n

theorem sourceActualCompositeCoefficient_prefixMax_le (s : Shell) (N D q : ℕ)
    (hN : 2 ≤ N) (hq : 0 < q) (hcop : q.Coprime N) :
    unitSampleSourcePrefixMaxError (sourceActualCompositeCoefficient s) N q ≤
      2*sourceActualGridGoodError s N D q + sourceActualGridBadError s N D q +
        2*(∑ n ∈ Finset.Icc 1 N, sourceActualBoundaryPositiveEnvelope s D N n) /
          (q.totient : ℝ) := by
  have happ := unitSampleSourcePrefixMaxError_finite_approximation_le
    (Finset.univ : Finset Unit) (fun _ => (1 : ℝ))
    (fun _ => sourceActualGridGoodShellSource s D)
    (sourceActualCompositeCoefficient s) (sourceActualBoundaryPositiveEnvelope s D) N q (by
      intro n hn
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, one_mul]
        using sourceActualCompositeCoefficient_good_approximation s N D n hN)
  simp only [abs_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
    at happ
  have hgood := (unitSampleSourcePrefixMaxError_shell_le
      (sourceActualGridGoodRectangleSource s D) s N q).trans
    (mul_le_mul_of_nonneg_left (sourceActualGridGoodRectangleSource_prefixMax_le s N D q hq hcop)
      (by norm_num : (0 : ℝ) ≤ 2))
  have hbad := sourceActualBoundaryPositiveEnvelope_prefixMax_le s N D q hN hq hcop
  change unitSampleSourcePrefixMaxError (sourceActualGridGoodShellSource s D) N q ≤ _ at hgood
  linarith

end GoldbachChowla
