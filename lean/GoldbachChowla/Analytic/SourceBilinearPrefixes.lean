import GoldbachChowla.Analytic.SourceBilinearLargeSieve

/-! Normalized high-conductor means of genuine maximal hyperbolic prefixes.
The maximizing prefix may vary with the primitive character. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open BombieriVinogradov

namespace GoldbachChowla

def sourcePrimitiveRectangularPrefixMean
    (a b : ℤ → ℂ) (H : ℕ) (Ma Mb : ℤ) (Na Nb : ℕ) (S : Finset ℕ) : ℝ :=
  sourcePrimitiveNormalizedMean (fun q χ =>
    rectangularSharpHyperbolicPrefixMaxAmplitudeUpTo a b H Ma Mb Na Nb q χ) S

/-- No maximal-prefix distribution estimate is assumed: the finite maximum
is bounded using the proved arbitrary-coefficient sharp hyperbola theorem. -/
theorem sourcePrimitiveRectangularPrefixMean_le
    (a b : ℤ → ℂ) (Ma Mb : ℤ) (Na Nb Q R H M : ℕ)
    (hQ : 0 < Q) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 Q)
    (hR : ∀ q ∈ S, R < q) (hM : 3 ≤ M) (hHM : H ≤ M)
    (hm1 : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), 1 ≤ m)
    (hmM : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), m ≤ (M : ℤ))
    (hn1 : ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), 1 ≤ n)
    (hnM : ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), n ≤ (M : ℤ))
    (hmnPos : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na),
      ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), 0 < m * n)
    (hmnM : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na),
      ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), m * n ≤ (M : ℤ)) :
    sourcePrimitiveRectangularPrefixMean a b H Ma Mb Na Nb S ≤
      (1 / ((R + 1 : ℕ) : ℝ)) *
        ((1 / 2 + (14 * Real.log (M : ℝ) + 4) / Real.pi) *
            rankOneRectangularLSRHS a b Ma Mb Na Nb Q +
          (8 / (Real.pi * (M : ℝ))) *
            rectangularCoefficientL1 a b Ma Mb Na Nb * weightedPrimitiveFamilyMass S) := by
  have hweighted := sourcePrimitiveNormalizedMean_le_weighted
    (fun q χ =>
      rectangularSharpHyperbolicPrefixMaxAmplitudeUpTo a b H Ma Mb Na Nb q χ)
    S R (fun _ _ => Real.sqrt_nonneg _) hR
  change sourcePrimitiveRectangularPrefixMean a b H Ma Mb Na Nb S ≤
    (1 / ((R + 1 : ℕ) : ℝ)) *
      rectangularSharpHyperbolicPrefixMaxWeightedPrimitiveMeanUpTo a b H Ma Mb Na Nb S
    at hweighted
  exact hweighted.trans (mul_le_mul_of_nonneg_left
    (rectangularSharpPrefixMaxMean_le a b Ma Mb Na Nb Q H M hQ S hS hM hHM
      hm1 hmM hn1 hnM hmnPos hmnM) (by positivity))

end GoldbachChowla
