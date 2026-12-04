import GoldbachChowla.Analytic.SourceActualGridDistribution
import GoldbachChowla.Analytic.SourceGlobalGridBVTransfer

/-! Modulus averages for the actual composite source coefficient.  The
proved moving-rectangle common error pays the five possible dimensions,
and the proved positive boundary-union mass pays the actual unit-sample
center.  No distribution, geometry, or mass hypothesis is supplied. -/

set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace GoldbachChowla

theorem sourceActualGridGoodBadError_BV_nat (s : Shell) (p D : ℕ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ Q : ℕ,
      (Q : ℝ) ≤ Real.sqrt N / (Real.log N)^(p + 7*(D+1) + 10) →
      (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => q.Coprime N),
        sourceActualGridGoodError s N D q) ≤ (5*C)*N/(Real.log N)^p ∧
      (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => q.Coprime N),
        sourceActualGridBadError s N D q) ≤ (5*C)*N/(Real.log N)^p := by
  obtain ⟨C, hC, hcommon⟩ := sourceActivePrimeGridCommonError_BV s p D hD
  refine ⟨C, hC, ?_⟩
  filter_upwards [hcommon] with N hN
  intro Q hQ
  let S := (Finset.Icc 1 Q).filter (fun q => q.Coprime N)
  have hgood (r : ℕ) (hr : r ∈ Finset.Icc 2 6) :
      (∑ q ∈ S, sourceActivePrimeGridCommonError N D r
        (sourceActualGridGoodBoxes s N D r) (sourcePrimeGridCellCoefficient N D r)
        (fun _ x => ∀ i, (x i).Coprime N) q) ≤ C*N/(Real.log N)^p := by
    have hbound := hN r hr Q (sourceActualGridGoodBoxes s N D r)
      (sourcePrimeGridCellCoefficient N D r) (fun _ x => ∀ i, (x i).Coprime N) hQ
      (by exact Finset.filter_subset _ _)
      (fun t _ => sourcePrimeGridCellCoefficient_abs_le_uniform N D r t hr)
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun q _ _ => sourceActivePrimeGridCommonError_nonneg N D r _ _ _ q)).trans hbound
  have hbad (r : ℕ) (hr : r ∈ Finset.Icc 2 6) :
      (∑ q ∈ S, sourceActivePrimeGridCommonError N D r
        (sourceActualGridBadBoxes s N D r) (fun _ => 512)
        (fun _ x => ∀ i, (x i).Coprime N) q) ≤ C*N/(Real.log N)^p := by
    have hbound := hN r hr Q (sourceActualGridBadBoxes s N D r)
      (fun _ => 512) (fun _ x => ∀ i, (x i).Coprime N) hQ
      (by exact Finset.filter_subset _ _) (by intro t ht; norm_num)
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun q _ _ => sourceActivePrimeGridCommonError_nonneg N D r _ _ _ q)).trans hbound
  constructor
  · change (∑ q ∈ S, ∑ r ∈ Finset.Icc 2 6, sourceActivePrimeGridCommonError N D r
        (sourceActualGridGoodBoxes s N D r) (sourcePrimeGridCellCoefficient N D r)
        (fun _ x => ∀ i, (x i).Coprime N) q) ≤ _
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ r ∈ Finset.Icc 2 6, C*N/(Real.log N)^p := Finset.sum_le_sum hgood
      _ = _ := by norm_num [Finset.sum_const, nsmul_eq_mul] <;> ring
  · change (∑ q ∈ S, ∑ r ∈ Finset.Icc 2 6, sourceActivePrimeGridCommonError N D r
        (sourceActualGridBadBoxes s N D r) (fun _ => 512)
        (fun _ x => ∀ i, (x i).Coprime N) q) ≤ _
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ r ∈ Finset.Icc 2 6, C*N/(Real.log N)^p := Finset.sum_le_sum hbad
      _ = _ := by norm_num [Finset.sum_const, nsmul_eq_mul] <;> ring

/-- The literal actual composite coefficient has maximal-prefix BV.
Every input in the proof is a proved theorem for the actual source. -/
theorem sourceActualCompositeCoefficient_prefixBV_nat (s : Shell) (p D : ℕ)
    (hD : p + 3 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ Q : ℕ,
      (Q : ℝ) ≤ Real.sqrt N / (Real.log N)^(p + 7*(D+1) + 10) →
      (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => q.Coprime N),
        unitSampleSourcePrefixMaxError (sourceActualCompositeCoefficient s) N q) ≤
          C*N/(Real.log N)^p := by
  obtain ⟨C, hC, herrors⟩ := sourceActualGridGoodBadError_BV_nat s p D (by omega)
  have hmass := sourceActualBoundaryPositiveEnvelope_mass_log_precision s (p+2) D (by omega)
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hCall : 0 < sourceWeightBoundaryUnionConstant := sourceWeightBoundaryUnionConstant_pos
  refine ⟨15*C + 4096*sourceWeightBoundaryUnionConstant, by positivity, ?_⟩
  filter_upwards [herrors, hmass, hlog.eventually_ge_atTop 1,
    eventually_ge_atTop (2 : ℕ)] with N herrorsN hmassN hL hN
  intro Q hQ
  let S := (Finset.Icc 1 Q).filter (fun q => q.Coprime N)
  let M : ℝ := ∑ n ∈ Finset.Icc 1 N, sourceActualBoundaryPositiveEnvelope s D N n
  have hLp : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hL
  have hM : 0 ≤ M := Finset.sum_nonneg
    (fun n _ => sourceActualBoundaryPositiveEnvelope_nonneg s D N n)
  have hQN : Q ≤ N := sourceGlobalGrid_bv_range_le_target N Q
    ((p + 7*(D+1) + 10 : ℕ) : ℝ) (by positivity) (by omega) hL
    (by simpa only [Real.rpow_natCast] using hQ)
  have hSN : S ⊆ Finset.Icc 1 N := by
    intro q hq
    have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    exact Finset.mem_Icc.mpr ⟨hi.1, hi.2.trans hQN⟩
  have hH := sourceGlobalGrid_inv_totient_sum_le N S hSN
  have hpoly : (1 + Real.log (N : ℝ))^2 ≤ 4*(Real.log N)^2 := by
    nlinarith [sq_nonneg (Real.log (N : ℝ) - 1)]
  have hcenter : 2*M*(∑ q ∈ S, 1/(q.totient : ℝ)) ≤
      (4096*sourceWeightBoundaryUnionConstant)*N/(Real.log N)^p := by
    calc
      _ ≤ 2*M*(1 + Real.log N)^2 :=
        mul_le_mul_of_nonneg_left hH (mul_nonneg (by norm_num) hM)
      _ ≤ (2*(512*sourceWeightBoundaryUnionConstant*N/(Real.log N)^(p+2))) *
          (4*(Real.log N)^2) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hmassN (by norm_num)) hpoly
          (sq_nonneg _) (by positivity)
      _ = _ := by rw [pow_add]; field_simp [hLp.ne'] <;> ring
  have hrow : ∀ q ∈ S,
      unitSampleSourcePrefixMaxError (sourceActualCompositeCoefficient s) N q ≤
        2*sourceActualGridGoodError s N D q + sourceActualGridBadError s N D q +
          2*M/(q.totient : ℝ) := by
    intro q hq
    have hi := Finset.mem_filter.mp hq
    exact sourceActualCompositeCoefficient_prefixMax_le s N D q hN
      (Finset.mem_Icc.mp hi.1).1 hi.2
  obtain ⟨hgood, hbad⟩ := herrorsN Q hQ
  change (∑ q ∈ S, unitSampleSourcePrefixMaxError (sourceActualCompositeCoefficient s) N q) ≤ _
  calc
    _ ≤ ∑ q ∈ S, (2*sourceActualGridGoodError s N D q +
        sourceActualGridBadError s N D q + 2*M/(q.totient : ℝ)) := Finset.sum_le_sum hrow
    _ = 2*(∑ q ∈ S, sourceActualGridGoodError s N D q) +
        (∑ q ∈ S, sourceActualGridBadError s N D q) +
          2*M*(∑ q ∈ S, 1/(q.totient : ℝ)) := by
      simp only [Finset.sum_add_distrib, div_eq_mul_inv, one_mul, ← Finset.mul_sum]
    _ ≤ 2*((5*C)*N/(Real.log N)^p) + (5*C)*N/(Real.log N)^p +
        (4096*sourceWeightBoundaryUnionConstant)*N/(Real.log N)^p :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hgood (by norm_num)) hbad) hcenter
    _ = _ := by ring

end GoldbachChowla
