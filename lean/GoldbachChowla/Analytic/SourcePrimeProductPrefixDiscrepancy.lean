import GoldbachChowla.Analytic.SourceRectangularPrefixDiscrepancy
import GoldbachChowla.Analytic.SourceBilinearScalar
import GoldbachChowla.Analytic.SourcePrimeProducts

/-! The finite maximal-prefix character reduction instantiated with the
actual grouped-prime multiplicity and the actual prime interval axis.
All finite box predicates, target-unit restrictions, and auxiliary
cofactor masks remain in the resulting primitive low/high means. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open BombieriVinogradov

namespace GoldbachChowla

def sourcePrimeProductPrefixDiscrepancy {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop) (N : ℕ) (J : Finset ℕ)
    (Y : ℕ) (Ma Mb : ℤ) (Na Nb q c : ℕ) : ℂ :=
  sourceRectangularPrefixDiscrepancy (sourcePrimeBoxCoeff I P)
    (sourcePrimeIntervalUnitCoeff N 1 J) Y Ma Mb Na Nb q c

def sourcePrimeProductPrefixDiscrepancyMax {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop) (N : ℕ) (J : Finset ℕ)
    (H : ℕ) (Ma Mb : ℤ) (Na Nb q : ℕ) : ℝ :=
  sourceRectangularPrefixDiscrepancyMax (sourcePrimeBoxCoeff I P)
    (sourcePrimeIntervalUnitCoeff N 1 J) H Ma Mb Na Nb q

theorem sourcePrimeProductPrefixDiscrepancy_norm_le_max {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop) (N : ℕ) (J : Finset ℕ)
    (H Y : ℕ) (hY : Y ≤ H) (Ma Mb : ℤ) (Na Nb q c : ℕ)
    (hcq : c < q) (hc : c.Coprime q) :
    ‖sourcePrimeProductPrefixDiscrepancy I P N J Y Ma Mb Na Nb q c‖ ≤
      sourcePrimeProductPrefixDiscrepancyMax I P N J H Ma Mb Na Nb q :=
  sourceRectangularPrefixDiscrepancy_norm_le_max _ _ H Y hY Ma Mb Na Nb q c hcq hc

theorem sourcePrimeProductPrefixDiscrepancyMax_sum_le_low_high {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop)
    (N H Q C : ℕ) (J : Finset ℕ) (Ma Mb : ℤ) (Na Nb : ℕ)
    (hm : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), 0 ≤ m)
    (hn : ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), 0 ≤ n) :
    (∑ q ∈ Finset.Icc 1 Q,
      sourcePrimeProductPrefixDiscrepancyMax I P N J H Ma Mb Na Nb q) ≤
      (∑ e ∈ Finset.Icc 1 Q, (1 / (e.totient : ℝ)) *
        sourcePrimitiveRectangularPrefixMean (sourceAuxiliaryUnitMask (sourcePrimeBoxCoeff I P) e)
          (sourcePrimeIntervalUnitCoeff N e J) H Ma Mb Na Nb (lowConductorSet N (Q / e) C)) +
      (∑ e ∈ Finset.Icc 1 Q, (1 / (e.totient : ℝ)) *
        sourcePrimitiveRectangularPrefixMean (sourceAuxiliaryUnitMask (sourcePrimeBoxCoeff I P) e)
          (sourcePrimeIntervalUnitCoeff N e J) H Ma Mb Na Nb (highConductorSet N (Q / e) C)) := by
  have h := sourceRectangularPrefixDiscrepancyMax_sum_le_low_high
    (sourcePrimeBoxCoeff I P) (sourcePrimeIntervalUnitCoeff N 1 J)
    H N Q C Ma Mb Na Nb hm hn
  simpa only [sourcePrimeProductPrefixDiscrepancyMax, sourceAuxiliaryUnitMask_primeInterval] using h

theorem sourcePrimeProductPrefixDiscrepancyMax_sum_le_low_high_zero {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop)
    (N H Q C : ℕ) (J : Finset ℕ) (Na Nb : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q,
      sourcePrimeProductPrefixDiscrepancyMax I P N J H 0 0 Na Nb q) ≤
      (∑ e ∈ Finset.Icc 1 Q, (1 / (e.totient : ℝ)) *
        sourcePrimitiveRectangularPrefixMean (sourceAuxiliaryUnitMask (sourcePrimeBoxCoeff I P) e)
          (sourcePrimeIntervalUnitCoeff N e J) H 0 0 Na Nb (lowConductorSet N (Q / e) C)) +
      (∑ e ∈ Finset.Icc 1 Q, (1 / (e.totient : ℝ)) *
        sourcePrimitiveRectangularPrefixMean (sourceAuxiliaryUnitMask (sourcePrimeBoxCoeff I P) e)
          (sourcePrimeIntervalUnitCoeff N e J) H 0 0 Na Nb (highConductorSet N (Q / e) C)) := by
  apply sourcePrimeProductPrefixDiscrepancyMax_sum_le_low_high
  · intro m hm
    have := (Finset.mem_Icc.mp hm).1
    omega
  · intro n hn
    have := (Finset.mem_Icc.mp hn).1
    omega

end GoldbachChowla
