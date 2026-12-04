import GoldbachChowla.Analytic.SourceBilinearPrimeProducts
import ErdosStraus.BombieriVinogradov.Reduction.ConductorSplit

/-! Finite aggregation of the actual prime-product high-conductor cells.

The existing disjoint conductor partition is reused, including its inverse
and direct first moments.  Auxiliary masks and the varying cutoff `Q/e`
survive the exact reindexing.  No eventual BV estimate is an input.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open BombieriVinogradov

namespace GoldbachChowla

theorem sourcePrimitiveQFactor_mono {P Q : ℕ} (hP : 0 < P) (hPQ : P ≤ Q) :
    primitiveBilinearQFactor P ≤ primitiveBilinearQFactor Q := by
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP
  have hPQreal : (P : ℝ) ≤ Q := by exact_mod_cast hPQ
  have hsq : (P : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 :=
    pow_le_pow_left₀ hPpos.le hPQreal 2
  have hlog := Real.log_le_log (pow_pos hPpos 2) hsq
  have hdiv := div_le_div_of_nonneg_right hlog
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hceil := Nat.ceil_mono hdiv
  have hcast : (⌈Real.log ((P : ℝ) ^ 2) / Real.log 2⌉₊ : ℝ) ≤
      (⌈Real.log ((Q : ℝ) ^ 2) / Real.log 2⌉₊ : ℝ) := by exact_mod_cast hceil
  unfold primitiveBilinearQFactor
  linarith

theorem sourceHighConductorSet_restrict (N Q C e : ℕ) :
    highConductorSet N (Q / e) C =
      highConductorSet N Q C ∩ Finset.Icc 2 (Q / e) := by
  ext d
  have hcut := Nat.div_le_self Q e
  simp only [highConductorSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_inter]
  omega

def sourceHighConductorFilteredCell (N Q C : ℕ)
    (hR : 0 < logConductorThreshold N C) (e i : ℕ) : Finset ℕ :=
  (dyadicConductorBlocks N Q C hR).cell i ∩ Finset.Icc 2 (Q / e)

theorem sourcePrimitiveRectangularMean_high_eq_cells
    (a b : ℤ → ℂ) (Ma Mb : ℤ) (Na Nb N Q C : ℕ)
    (hR : 0 < logConductorThreshold N C) (e : ℕ) :
    sourcePrimitiveRectangularMean a b Ma Mb Na Nb (highConductorSet N (Q / e) C) =
      ∑ i ∈ (dyadicConductorBlocks N Q C hR).index,
        sourcePrimitiveRectangularMean a b Ma Mb Na Nb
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
  unfold sourcePrimitiveRectangularMean sourcePrimitiveNormalizedMean
  rw [← hcover]
  exact Finset.sum_biUnion hpair

def sourceHighCofactorPrimeProductMean {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop)
    (N Q C : ℕ) (J : Finset ℕ) (Ma Mb : ℤ) (Na Nb : ℕ) : ℝ :=
  ∑ e ∈ Finset.Icc 1 Q, (1 / (e.totient : ℝ)) *
    sourcePrimitiveRectangularMean (sourceAuxiliaryUnitMask (sourcePrimeBoxCoeff I P) e)
      (sourcePrimeIntervalUnitCoeff N e J) Ma Mb Na Nb (highConductorSet N (Q / e) C)

theorem sourceHighCofactorPrimeProductMean_eq_cells {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop)
    (N Q C : ℕ) (hR : 0 < logConductorThreshold N C)
    (J : Finset ℕ) (Ma Mb : ℤ) (Na Nb : ℕ) :
    sourceHighCofactorPrimeProductMean I P N Q C J Ma Mb Na Nb =
      ∑ i ∈ (dyadicConductorBlocks N Q C hR).index,
        ∑ e ∈ Finset.Icc 1 Q, (1 / (e.totient : ℝ)) *
          sourcePrimitiveRectangularMean (sourceAuxiliaryUnitMask (sourcePrimeBoxCoeff I P) e)
            (sourcePrimeIntervalUnitCoeff N e J) Ma Mb Na Nb
            (sourceHighConductorFilteredCell N Q C hR e i) := by
  unfold sourceHighCofactorPrimeProductMean
  calc
    _ = ∑ e ∈ Finset.Icc 1 Q, (1 / (e.totient : ℝ)) *
        ∑ i ∈ (dyadicConductorBlocks N Q C hR).index,
          sourcePrimitiveRectangularMean (sourceAuxiliaryUnitMask (sourcePrimeBoxCoeff I P) e)
            (sourcePrimeIntervalUnitCoeff N e J) Ma Mb Na Nb
            (sourceHighConductorFilteredCell N Q C hR e i) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [sourcePrimitiveRectangularMean_high_eq_cells _ _ Ma Mb Na Nb N Q C hR e]
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]

def sourceHighConductorCellScalar (Na Nb i : ℕ) : ℝ :=
  Real.sqrt (Na : ℝ) * Real.sqrt (Nb : ℝ) / (i : ℝ) +
    2 * primitiveBilinearQFactor (2 * i) * (Real.sqrt (Na : ℝ) + Real.sqrt (Nb : ℝ)) +
    4 * primitiveBilinearQFactor (2 * i) ^ 2 * (i : ℝ)

def sourceHighConductorScalarBound (N Q C Na Nb : ℕ) : ℝ :=
  2 * Real.sqrt (Na : ℝ) * Real.sqrt (Nb : ℝ) / (logConductorThreshold N C : ℝ) +
    2 * primitiveBilinearQFactor (4 * Q) * (Real.sqrt (Na : ℝ) + Real.sqrt (Nb : ℝ)) *
      ((Nat.log2 N + 1 : ℕ) : ℝ) +
    8 * primitiveBilinearQFactor (4 * Q) ^ 2 * (Q : ℝ)

theorem sourceHighConductorCellScalar_sum_le
    (N Q C Na Nb : ℕ) (hQ : Q ≤ N) (hR : 0 < logConductorThreshold N C) :
    (∑ i ∈ (dyadicConductorBlocks N Q C hR).index, sourceHighConductorCellScalar Na Nb i) ≤
      sourceHighConductorScalarBound N Q C Na Nb := by
  let B := dyadicConductorBlocks N Q C hR
  let A : ℝ := Real.sqrt (Na : ℝ)
  let T : ℝ := Real.sqrt (Nb : ℝ)
  let L : ℝ := primitiveBilinearQFactor (4 * Q)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have hL : 0 ≤ L := zero_le_one.trans (one_le_primitiveBilinearQFactor (4 * Q))
  have hfactor : ∀ i ∈ B.index, primitiveBilinearQFactor (2 * i) ≤ L := by
    intro i hi
    have hiSum : (i : ℝ) ≤ ∑ j ∈ B.index, (j : ℝ) :=
      Finset.single_le_sum (fun j _ => Nat.cast_nonneg j) hi
    have hiReal : (i : ℝ) ≤ 2 * (Q : ℝ) := hiSum.trans B.lower_sum_le
    have hiQ : i ≤ 2 * Q := by exact_mod_cast hiReal
    exact sourcePrimitiveQFactor_mono (by have := B.lower_pos i hi; omega) (by omega)
  have hmajor : ∀ i ∈ B.index, sourceHighConductorCellScalar Na Nb i ≤
      A * T * (i : ℝ)⁻¹ + 2 * L * (A + T) + 4 * L ^ 2 * (i : ℝ) := by
    intro i hi
    have hci : 0 ≤ primitiveBilinearQFactor (2 * i) :=
      zero_le_one.trans (one_le_primitiveBilinearQFactor (2 * i))
    have hcisq := pow_le_pow_left₀ hci (hfactor i hi) 2
    unfold sourceHighConductorCellScalar
    rw [div_eq_mul_inv]
    exact add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hfactor i hi) (by norm_num : (0 : ℝ) ≤ 2))
        (add_nonneg hA hT)))
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcisq (by norm_num : (0 : ℝ) ≤ 4)) (Nat.cast_nonneg i))
  have hcard : (B.index.card : ℝ) ≤ ((Nat.log2 N + 1 : ℕ) : ℝ) := by
    exact_mod_cast dyadicConductorBlocks_index_card_le N Q C hR hQ
  have hinv := mul_le_mul_of_nonneg_left B.inv_lower_sum_le (mul_nonneg hA hT)
  have hcount := mul_le_mul_of_nonneg_left hcard (show 0 ≤ 2 * L * (A + T) by positivity)
  have hlinear := mul_le_mul_of_nonneg_left B.lower_sum_le
    (show 0 ≤ 4 * L ^ 2 by positivity)
  calc
    _ ≤ ∑ i ∈ B.index, (A * T * (i : ℝ)⁻¹ + 2 * L * (A + T) + 4 * L ^ 2 * (i : ℝ)) :=
      Finset.sum_le_sum hmajor
    _ = A * T * (∑ i ∈ B.index, (i : ℝ)⁻¹) +
        2 * L * (A + T) * (B.index.card : ℝ) +
        4 * L ^ 2 * (∑ i ∈ B.index, (i : ℝ)) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ A * T * (2 / (logConductorThreshold N C : ℝ)) +
        2 * L * (A + T) * ((Nat.log2 N + 1 : ℕ) : ℝ) + 4 * L ^ 2 * (2 * (Q : ℝ)) :=
      add_le_add (add_le_add hinv hcount) hlinear
    _ = _ := by unfold sourceHighConductorScalarBound; dsimp only [A, T, L]; ring

/-- A fully finite high-conductor bound for actual prime-product blocks.
The only side conditions concern the explicit cutoff and conductor range. -/
theorem sourceHighCofactorPrimeProductMean_le_explicit {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop)
    (N Q C : ℕ) (hQ : Q ≤ N) (hR : 0 < logConductorThreshold N C)
    (J : Finset ℕ) (Ma Mb : ℤ) (Na Nb : ℕ) :
    sourceHighCofactorPrimeProductMean I P N Q C J Ma Mb Na Nb ≤
      conductorHarmonicFactor Q ^ 2 *
        ((k.factorial : ℝ) * Real.sqrt (Na : ℝ) * Real.sqrt (Nb : ℝ)) *
          sourceHighConductorScalarBound N Q C Na Nb := by
  let B := dyadicConductorBlocks N Q C hR
  let E : ℝ := (k.factorial : ℝ) * Real.sqrt (Na : ℝ) * Real.sqrt (Nb : ℝ)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  rw [sourceHighCofactorPrimeProductMean_eq_cells I P N Q C hR J Ma Mb Na Nb]
  calc
    _ ≤ ∑ i ∈ B.index, conductorHarmonicFactor Q ^ 2 *
        (E * sourceHighConductorCellScalar Na Nb i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact sourceDyadicCofactorPrimeProductMean_le I P N Q J Ma Mb Na Nb i (B.lower_pos i hi)
        (fun e => sourceHighConductorFilteredCell N Q C hR e i) (by
          intro e _
          exact Finset.inter_subset_left.trans
            (dyadicConductorBlocks_cell_subset_Ioc N Q C hR i))
    _ = conductorHarmonicFactor Q ^ 2 * E *
        ∑ i ∈ B.index, sourceHighConductorCellScalar Na Nb i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ conductorHarmonicFactor Q ^ 2 * E * sourceHighConductorScalarBound N Q C Na Nb :=
      mul_le_mul_of_nonneg_left (sourceHighConductorCellScalar_sum_le N Q C Na Nb hQ hR)
        (mul_nonneg (sq_nonneg _) hE)

end GoldbachChowla
