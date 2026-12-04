import GoldbachChowla.Analytic.SourceHighConductorPrefixes

/-! High-conductor aggregation for actual maximal product prefixes.

Both cofactor masks and the varying cutoff `Q/e` remain in every finite
summand.  The main term is the already proved non-prefix scalar bound
times the logarithmic Perron factor; the sharp-prefix remainder is explicit.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open BombieriVinogradov

namespace GoldbachChowla

theorem sourcePrimitiveRectangularPrefixMean_high_eq_cells
    (a b : ℤ → ℂ) (H : ℕ) (Ma Mb : ℤ) (Na Nb N Q C : ℕ)
    (hR : 0 < logConductorThreshold N C) (e : ℕ) :
    sourcePrimitiveRectangularPrefixMean a b H Ma Mb Na Nb
        (highConductorSet N (Q / e) C) =
      ∑ i ∈ (dyadicConductorBlocks N Q C hR).index,
        sourcePrimitiveRectangularPrefixMean a b H Ma Mb Na Nb
          (sourceHighConductorFilteredCell N Q C hR e i) := by
  let B := dyadicConductorBlocks N Q C hR
  have hcover : B.index.biUnion (fun i => sourceHighConductorFilteredCell N Q C hR e i) =
      highConductorSet N (Q / e) C := by
    change B.index.biUnion (fun i => B.cell i ∩ Finset.Icc 2 (Q / e)) = _
    rw [← Finset.biUnion_inter, B.cover, ← sourceHighConductorSet_restrict]
  have hpair : (↑B.index : Set ℕ).PairwiseDisjoint
      (fun i => sourceHighConductorFilteredCell N Q C hR e i) := by
    intro i hi j hj hij
    exact (B.pairwise hi hj hij).mono Finset.inter_subset_left Finset.inter_subset_left
  unfold sourcePrimitiveRectangularPrefixMean sourcePrimitiveNormalizedMean
  rw [← hcover]
  exact Finset.sum_biUnion hpair

def sourceHighCofactorPrimeProductPrefixMean {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop)
    (N Q C : ℕ) (J : Finset ℕ) (H : ℕ) (Ma Mb : ℤ) (Na Nb : ℕ) : ℝ :=
  ∑ e ∈ Finset.Icc 1 Q, (1 / (e.totient : ℝ)) *
    sourcePrimitiveRectangularPrefixMean
      (sourceAuxiliaryUnitMask (sourcePrimeBoxCoeff I P) e)
      (sourcePrimeIntervalUnitCoeff N e J) H Ma Mb Na Nb
      (highConductorSet N (Q / e) C)

theorem sourceHighCofactorPrimeProductPrefixMean_eq_cells {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop)
    (N Q C : ℕ) (hR : 0 < logConductorThreshold N C)
    (J : Finset ℕ) (H : ℕ) (Ma Mb : ℤ) (Na Nb : ℕ) :
    sourceHighCofactorPrimeProductPrefixMean I P N Q C J H Ma Mb Na Nb =
      ∑ i ∈ (dyadicConductorBlocks N Q C hR).index,
        ∑ e ∈ Finset.Icc 1 Q, (1 / (e.totient : ℝ)) *
          sourcePrimitiveRectangularPrefixMean
            (sourceAuxiliaryUnitMask (sourcePrimeBoxCoeff I P) e)
            (sourcePrimeIntervalUnitCoeff N e J) H Ma Mb Na Nb
            (sourceHighConductorFilteredCell N Q C hR e i) := by
  unfold sourceHighCofactorPrimeProductPrefixMean
  calc
    _ = ∑ e ∈ Finset.Icc 1 Q, (1 / (e.totient : ℝ)) *
        ∑ i ∈ (dyadicConductorBlocks N Q C hR).index,
          sourcePrimitiveRectangularPrefixMean
            (sourceAuxiliaryUnitMask (sourcePrimeBoxCoeff I P) e)
            (sourcePrimeIntervalUnitCoeff N e J) H Ma Mb Na Nb
            (sourceHighConductorFilteredCell N Q C hR e i) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [sourcePrimitiveRectangularPrefixMean_high_eq_cells
        _ _ H Ma Mb Na Nb N Q C hR e]
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]

theorem sourceDyadicCofactorPrimeProductPrefixMean_le {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop)
    (N E : ℕ) (J : Finset ℕ) (Na Nb V H M : ℕ)
    (hNa : 0 < Na) (hNb : 0 < Nb) (hV : 0 < V)
    (hM : 3 ≤ M) (hHM : H ≤ M) (hprod : Na * Nb ≤ M)
    (S : ℕ → Finset ℕ)
    (hS : ∀ e ∈ Finset.Icc 1 E, S e ⊆ Finset.Ioc V (2 * V)) :
    (∑ e ∈ Finset.Icc 1 E, (1 / (e.totient : ℝ)) *
      sourcePrimitiveRectangularPrefixMean
        (sourceAuxiliaryUnitMask (sourcePrimeBoxCoeff I P) e)
        (sourcePrimeIntervalUnitCoeff N e J) H 0 0 Na Nb (S e)) ≤
      conductorHarmonicFactor E ^ 2 *
        (sourcePrefixKernelFactor M *
          (((k.factorial : ℝ) * Real.sqrt (Na : ℝ) * Real.sqrt (Nb : ℝ)) *
            sourceHighConductorCellScalar Na Nb V) +
          (24 / (Real.pi * (M : ℝ))) * (k.factorial : ℝ) * Na * Nb * V) := by
  let B : ℝ := sourcePrefixKernelFactor M *
      (((k.factorial : ℝ) * Real.sqrt (Na : ℝ) * Real.sqrt (Nb : ℝ)) *
        sourceHighConductorCellScalar Na Nb V) +
      (24 / (Real.pi * (M : ℝ))) * (k.factorial : ℝ) * Na * Nb * V
  have hc : 0 ≤ primitiveBilinearQFactor (2 * V) :=
    zero_le_one.trans (one_le_primitiveBilinearQFactor (2 * V))
  have hscalar : 0 ≤ sourceHighConductorCellScalar Na Nb V := by
    unfold sourceHighConductorCellScalar
    positivity
  have hkernel := sourcePrefixKernelFactor_nonneg M
  have hB : 0 ≤ B := by dsimp [B]; positivity
  change _ ≤ conductorHarmonicFactor E ^ 2 * B
  calc
    _ ≤ ∑ e ∈ Finset.Icc 1 E, (1 / (e.totient : ℝ)) * B := by
      apply Finset.sum_le_sum
      intro e he
      exact mul_le_mul_of_nonneg_left
        (sourceDyadicPrimeProductPrefixMean_le I P N e J Na Nb V H M
          hNa hNb hV hM hHM hprod (S e) (hS e he)) (by positivity)
    _ = (∑ e ∈ Finset.Icc 1 E, (1 / (e.totient : ℝ))) * B := by
      rw [Finset.sum_mul]
    _ ≤ conductorHarmonicFactor E ^ 2 * B :=
      mul_le_mul_of_nonneg_right (by
        simpa only [one_div] using sum_inv_totient_le_harmonic_sq E) hB

/-- A finite bound for the genuine high-conductor maximal-prefix mean.
The only assumptions are explicit cutoff and containing-rectangle geometry.
The original target masks, all auxiliary cofactor masks, and `Q/e` survive. -/
theorem sourceHighCofactorPrimeProductPrefixMean_le_explicit {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop)
    (N Q C : ℕ) (hQN : Q ≤ N) (hR : 0 < logConductorThreshold N C)
    (J : Finset ℕ) (H Na Nb M : ℕ)
    (hNa : 0 < Na) (hNb : 0 < Nb) (hM : 3 ≤ M)
    (hHM : H ≤ M) (hprod : Na * Nb ≤ M) :
    sourceHighCofactorPrimeProductPrefixMean I P N Q C J H 0 0 Na Nb ≤
      sourcePrefixKernelFactor M * conductorHarmonicFactor Q ^ 2 *
        ((k.factorial : ℝ) * Real.sqrt (Na : ℝ) * Real.sqrt (Nb : ℝ)) *
          sourceHighConductorScalarBound N Q C Na Nb +
      (48 / (Real.pi * (M : ℝ))) * (k.factorial : ℝ) * Na * Nb * Q *
        conductorHarmonicFactor Q ^ 2 := by
  let B := dyadicConductorBlocks N Q C hR
  let A : ℝ := sourcePrefixKernelFactor M
  let E : ℝ := (k.factorial : ℝ) * Real.sqrt (Na : ℝ) * Real.sqrt (Nb : ℝ)
  let D : ℝ := (24 / (Real.pi * (M : ℝ))) * (k.factorial : ℝ) * Na * Nb
  have hA : 0 ≤ A := sourcePrefixKernelFactor_nonneg M
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  rw [sourceHighCofactorPrimeProductPrefixMean_eq_cells I P N Q C hR J H 0 0 Na Nb]
  calc
    _ ≤ ∑ i ∈ B.index, conductorHarmonicFactor Q ^ 2 *
        (A * (E * sourceHighConductorCellScalar Na Nb i) + D * (i : ℝ)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact sourceDyadicCofactorPrimeProductPrefixMean_le I P N Q J Na Nb i H M
        hNa hNb (B.lower_pos i hi) hM hHM hprod
        (fun e => sourceHighConductorFilteredCell N Q C hR e i) (by
          intro e _
          exact Finset.inter_subset_left.trans
            (dyadicConductorBlocks_cell_subset_Ioc N Q C hR i))
    _ = conductorHarmonicFactor Q ^ 2 *
        (A * E * (∑ i ∈ B.index, sourceHighConductorCellScalar Na Nb i) +
          D * (∑ i ∈ B.index, (i : ℝ))) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ conductorHarmonicFactor Q ^ 2 *
        (A * E * sourceHighConductorScalarBound N Q C Na Nb + D * (2 * (Q : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (sourceHighConductorCellScalar_sum_le N Q C Na Nb hQN hR)
          (mul_nonneg hA hE))
        (mul_le_mul_of_nonneg_left B.lower_sum_le hD)
    _ = _ := by
      dsimp only [A, E, D]
      ring

end GoldbachChowla
