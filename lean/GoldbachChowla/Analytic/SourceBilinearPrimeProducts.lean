import GoldbachChowla.Analytic.SourceBilinearScalar
import GoldbachChowla.Analytic.SourcePrimeProducts

/-! The high-conductor rectangle estimate instantiated with actual
prime-product multiplicities on the grouped axis and actual primes on the
other axis.  All finite-box restrictions and auxiliary unit masks remain.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open BombieriVinogradov

namespace GoldbachChowla

theorem sourcePrimeBoxCoeff_energy_sqrt_le {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop) (M : ℤ) (T : ℕ) :
    Real.sqrt (∑ n ∈ Finset.Icc (M + 1) (M + T), ‖sourcePrimeBoxCoeff I P n‖ ^ 2) ≤
      (k.factorial : ℝ) * Real.sqrt (T : ℝ) := by
  refine (Real.sqrt_le_sqrt (sourcePrimeBoxCoeff_energy_le I P M T)).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg (k.factorial : ℝ)), Real.sqrt_sq (Nat.cast_nonneg _)]

theorem sourceDyadicPrimitivePrimeProductMean_le {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop)
    (N e : ℕ) (J : Finset ℕ) (Ma Mb : ℤ) (Na Nb V : ℕ)
    (hV : 0 < V) (S : Finset ℕ) (hS : S ⊆ Finset.Ioc V (2 * V)) :
    sourcePrimitiveRectangularMean (sourceAuxiliaryUnitMask (sourcePrimeBoxCoeff I P) e)
        (sourcePrimeIntervalUnitCoeff N e J) Ma Mb Na Nb S ≤
      ((k.factorial : ℝ) * Real.sqrt (Na : ℝ) * Real.sqrt (Nb : ℝ)) *
      (Real.sqrt (Na : ℝ) * Real.sqrt (Nb : ℝ) / (V : ℝ) +
        2 * primitiveBilinearQFactor (2 * V) * (Real.sqrt (Na : ℝ) + Real.sqrt (Nb : ℝ)) +
        4 * primitiveBilinearQFactor (2 * V) ^ 2 * (V : ℝ)) := by
  refine (sourceDyadicPrimitivePrimeIntervalMean_scalar (sourcePrimeBoxCoeff I P)
    N e J Ma Mb Na Nb V hV S hS).trans ?_
  apply mul_le_mul_of_nonneg_right
  · exact mul_le_mul_of_nonneg_right (sourcePrimeBoxCoeff_energy_sqrt_le I P Ma Na)
      (Real.sqrt_nonneg _)
  · have hc : 0 ≤ primitiveBilinearQFactor (2 * V) :=
      zero_le_one.trans (one_le_primitiveBilinearQFactor (2 * V))
    positivity

theorem sourceDyadicPrimitivePrimeProductMean_le_sixteen {k : ℕ} (hk : k ≤ 16)
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop)
    (N e : ℕ) (J : Finset ℕ) (Ma Mb : ℤ) (Na Nb V : ℕ)
    (hV : 0 < V) (S : Finset ℕ) (hS : S ⊆ Finset.Ioc V (2 * V)) :
    sourcePrimitiveRectangularMean (sourceAuxiliaryUnitMask (sourcePrimeBoxCoeff I P) e)
        (sourcePrimeIntervalUnitCoeff N e J) Ma Mb Na Nb S ≤
      (((16 : ℕ).factorial : ℝ) * Real.sqrt (Na : ℝ) * Real.sqrt (Nb : ℝ)) *
      (Real.sqrt (Na : ℝ) * Real.sqrt (Nb : ℝ) / (V : ℝ) +
        2 * primitiveBilinearQFactor (2 * V) * (Real.sqrt (Na : ℝ) + Real.sqrt (Nb : ℝ)) +
        4 * primitiveBilinearQFactor (2 * V) ^ 2 * (V : ℝ)) := by
  refine (sourceDyadicPrimitivePrimeProductMean_le I P N e J Ma Mb Na Nb V hV S hS).trans ?_
  have hfac : (k.factorial : ℝ) ≤ ((16 : ℕ).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hk
  have hc : 0 ≤ primitiveBilinearQFactor (2 * V) :=
    zero_le_one.trans (one_le_primitiveBilinearQFactor (2 * V))
  gcongr

/-- Summing the auxiliary cofactor costs at most the square of its harmonic
factor.  The masks still vary with the actual cofactor in every summand. -/
theorem sourceDyadicCofactorPrimeProductMean_le {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop)
    (N E : ℕ) (J : Finset ℕ) (Ma Mb : ℤ) (Na Nb V : ℕ)
    (hV : 0 < V) (S : ℕ → Finset ℕ)
    (hS : ∀ e ∈ Finset.Icc 1 E, S e ⊆ Finset.Ioc V (2 * V)) :
    (∑ e ∈ Finset.Icc 1 E, (1 / (e.totient : ℝ)) *
      sourcePrimitiveRectangularMean (sourceAuxiliaryUnitMask (sourcePrimeBoxCoeff I P) e)
        (sourcePrimeIntervalUnitCoeff N e J) Ma Mb Na Nb (S e)) ≤
      conductorHarmonicFactor E ^ 2 *
        (((k.factorial : ℝ) * Real.sqrt (Na : ℝ) * Real.sqrt (Nb : ℝ)) *
        (Real.sqrt (Na : ℝ) * Real.sqrt (Nb : ℝ) / (V : ℝ) +
          2 * primitiveBilinearQFactor (2 * V) * (Real.sqrt (Na : ℝ) + Real.sqrt (Nb : ℝ)) +
          4 * primitiveBilinearQFactor (2 * V) ^ 2 * (V : ℝ))) := by
  let B : ℝ := ((k.factorial : ℝ) * Real.sqrt (Na : ℝ) * Real.sqrt (Nb : ℝ)) *
    (Real.sqrt (Na : ℝ) * Real.sqrt (Nb : ℝ) / (V : ℝ) +
      2 * primitiveBilinearQFactor (2 * V) * (Real.sqrt (Na : ℝ) + Real.sqrt (Nb : ℝ)) +
      4 * primitiveBilinearQFactor (2 * V) ^ 2 * (V : ℝ))
  have hc : 0 ≤ primitiveBilinearQFactor (2 * V) :=
    zero_le_one.trans (one_le_primitiveBilinearQFactor (2 * V))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  change _ ≤ conductorHarmonicFactor E ^ 2 * B
  calc
    _ ≤ ∑ e ∈ Finset.Icc 1 E, (1 / (e.totient : ℝ)) * B := by
      apply Finset.sum_le_sum
      intro e he
      exact mul_le_mul_of_nonneg_left
        (sourceDyadicPrimitivePrimeProductMean_le I P N e J Ma Mb Na Nb V hV (S e) (hS e he))
        (by positivity)
    _ = (∑ e ∈ Finset.Icc 1 E, (1 / (e.totient : ℝ))) * B := by
      rw [Finset.sum_mul]
    _ ≤ conductorHarmonicFactor E ^ 2 * B := by
      apply mul_le_mul_of_nonneg_right _ hB
      simpa only [one_div] using sum_inv_totient_le_harmonic_sq E

end GoldbachChowla
