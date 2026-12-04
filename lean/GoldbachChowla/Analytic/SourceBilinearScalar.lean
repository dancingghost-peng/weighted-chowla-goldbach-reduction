import GoldbachChowla.Analytic.SourceBilinearLargeSieve

/-! Explicit conductor-cell bounds for masked source rectangles.
The scalar has the four shapes needed by the manuscript: `V`, `sqrt Na`,
`sqrt Nb`, and `sqrt Na * sqrt Nb / V`, with explicit logarithmic factors.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open BombieriVinogradov

namespace GoldbachChowla

theorem sourceLargeSieveSqrt_le (T Q : ℕ) (hQ : 0 < Q) :
    Real.sqrt (largeSieveBound T (1 / (Q : ℝ) ^ 2)) ≤
      Real.sqrt (T : ℝ) + primitiveBilinearQFactor Q * (Q : ℝ) := by
  let c : ℝ := primitiveBilinearQFactor Q
  have hc : 1 ≤ c := one_le_primitiveBilinearQFactor Q
  have hc0 : 0 ≤ c := by linarith
  have hcsq : c ≤ c ^ 2 := by nlinarith
  have hterm := mul_le_mul_of_nonneg_right hcsq (sq_nonneg (Q : ℝ))
  have hroot := Real.sq_sqrt (Nat.cast_nonneg T : (0 : ℝ) ≤ T)
  have hcross : 0 ≤ Real.sqrt (T : ℝ) * (c * (Q : ℝ)) := by positivity
  have hmaj : (T : ℝ) + c * (Q : ℝ) ^ 2 ≤
      (Real.sqrt (T : ℝ) + c * (Q : ℝ)) ^ 2 := by
    nlinarith
  have hLS : largeSieveBound T (1 / (Q : ℝ) ^ 2) = (T : ℝ) + c * (Q : ℝ) ^ 2 := by
    simpa only [vaughanBilinearLargeSieveConstant, c, primitiveBilinearQFactor] using
      vaughanBilinearLargeSieveConstant_eq_explicit T Q hQ
  rw [hLS]
  exact (Real.sqrt_le_sqrt hmaj).trans_eq (Real.sqrt_sq (by positivity))

theorem sourceRankOneLSRHS_le_energy_majorant
    (a b : ℤ → ℂ) (Ma Mb : ℤ) (Na Nb Q : ℕ) (hQ : 0 < Q) :
    rankOneRectangularLSRHS a b Ma Mb Na Nb Q ≤
      (Real.sqrt (∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na), ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), ‖b n‖ ^ 2)) *
      ((Real.sqrt (Na : ℝ) + primitiveBilinearQFactor Q * Q) *
        (Real.sqrt (Nb : ℝ) + primitiveBilinearQFactor Q * Q)) := by
  have hδ : (0 : ℝ) < 1 / (Q : ℝ) ^ 2 := by positivity
  have hNa := largeSieveBound_nonneg Na hδ
  have hNb := largeSieveBound_nonneg Nb hδ
  unfold rankOneRectangularLSRHS
  rw [Real.sqrt_mul hNa, Real.sqrt_mul hNb]
  calc
    _ = (Real.sqrt (∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na), ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), ‖b n‖ ^ 2)) *
        (Real.sqrt (largeSieveBound Na (1 / (Q : ℝ) ^ 2)) *
          Real.sqrt (largeSieveBound Nb (1 / (Q : ℝ) ^ 2))) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (sourceLargeSieveSqrt_le Na Q hQ)
        (sourceLargeSieveSqrt_le Nb Q hQ) (Real.sqrt_nonneg _) (by
          have hc : 0 ≤ primitiveBilinearQFactor Q :=
            (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_primitiveBilinearQFactor Q)
          positivity)

theorem sourceDyadicPrimitiveMaskedRectangularMean_scalar
    (a b : ℤ → ℂ) (e : ℕ) (Ma Mb : ℤ) (Na Nb V : ℕ)
    (hV : 0 < V) (S : Finset ℕ) (hS : S ⊆ Finset.Ioc V (2 * V)) :
    sourcePrimitiveRectangularMean (sourceAuxiliaryUnitMask a e)
        (sourceAuxiliaryUnitMask b e) Ma Mb Na Nb S ≤
      (Real.sqrt (∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na), ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), ‖b n‖ ^ 2)) *
      (Real.sqrt (Na : ℝ) * Real.sqrt (Nb : ℝ) / (V : ℝ) +
        2 * primitiveBilinearQFactor (2 * V) * (Real.sqrt (Na : ℝ) + Real.sqrt (Nb : ℝ)) +
        4 * primitiveBilinearQFactor (2 * V) ^ 2 * (V : ℝ)) := by
  have hQ : 0 < 2 * V := by omega
  have hSQ : S ⊆ Finset.Icc 1 (2 * V) := by
    intro q hq
    obtain ⟨hqV, hq2V⟩ := Finset.mem_Ioc.mp (hS hq)
    exact Finset.mem_Icc.mpr ⟨by omega, hq2V⟩
  have hRS : ∀ q ∈ S, V < q := fun q hq => (Finset.mem_Ioc.mp (hS hq)).1
  have hmean := sourcePrimitiveMaskedRectangularMean_le a b e Ma Mb Na Nb (2 * V) V
    hQ S hSQ hRS
  have hmajor := sourceRankOneLSRHS_le_energy_majorant a b Ma Mb Na Nb (2 * V) hQ
  let E : ℝ :=
    Real.sqrt (∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na), ‖a m‖ ^ 2) *
      Real.sqrt (∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), ‖b n‖ ^ 2)
  let A : ℝ := Real.sqrt (Na : ℝ)
  let B : ℝ := Real.sqrt (Nb : ℝ)
  let c : ℝ := primitiveBilinearQFactor (2 * V)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hc : 0 ≤ c := zero_le_one.trans (one_le_primitiveBilinearQFactor (2 * V))
  have hVr : (0 : ℝ) < V := by exact_mod_cast hV
  have hsucc : (V : ℝ) ≤ ((V + 1 : ℕ) : ℝ) := by norm_num
  have hinv : (1 : ℝ) / ((V + 1 : ℕ) : ℝ) ≤ 1 / (V : ℝ) :=
    div_le_div_of_nonneg_left zero_le_one hVr hsucc
  have hfactor : 0 ≤ E * ((A + c * ((2 * V : ℕ) : ℝ)) *
      (B + c * ((2 * V : ℕ) : ℝ))) := by positivity
  calc
    _ ≤ (1 / ((V + 1 : ℕ) : ℝ)) * rankOneRectangularLSRHS a b Ma Mb Na Nb (2 * V) := hmean
    _ ≤ (1 / ((V + 1 : ℕ) : ℝ)) *
        (E * ((A + c * ((2 * V : ℕ) : ℝ)) * (B + c * ((2 * V : ℕ) : ℝ)))) :=
      mul_le_mul_of_nonneg_left hmajor (by positivity)
    _ ≤ (1 / (V : ℝ)) *
        (E * ((A + c * ((2 * V : ℕ) : ℝ)) * (B + c * ((2 * V : ℕ) : ℝ)))) :=
      mul_le_mul_of_nonneg_right hinv hfactor
    _ = _ := by
      change (1 / (V : ℝ)) *
        (E * ((A + c * ((2 * V : ℕ) : ℝ)) * (B + c * ((2 * V : ℕ) : ℝ)))) =
          E * (A * B / (V : ℝ) + 2 * c * (A + B) + 4 * c ^ 2 * (V : ℝ))
      push_cast
      field_simp [hVr.ne']
      ring

theorem sourceAuxiliaryUnitMask_primeInterval (N e : ℕ) (I : Finset ℕ) :
    sourceAuxiliaryUnitMask (sourcePrimeIntervalUnitCoeff N 1 I) e =
      sourcePrimeIntervalUnitCoeff N e I := by
  funext p
  unfold sourceAuxiliaryUnitMask sourcePrimeIntervalUnitCoeff
  split_ifs <;> simp_all

/-- The explicit high-conductor bound for an actual masked prime block.
Only the grouped left coefficients retain their exact finite energy. -/
theorem sourceDyadicPrimitivePrimeIntervalMean_scalar
    (a : ℤ → ℂ) (N e : ℕ) (I : Finset ℕ) (Ma Mb : ℤ)
    (Na Nb V : ℕ) (hV : 0 < V) (S : Finset ℕ)
    (hS : S ⊆ Finset.Ioc V (2 * V)) :
    sourcePrimitiveRectangularMean (sourceAuxiliaryUnitMask a e)
        (sourcePrimeIntervalUnitCoeff N e I) Ma Mb Na Nb S ≤
      (Real.sqrt (∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na), ‖a m‖ ^ 2) *
        Real.sqrt (Nb : ℝ)) *
      (Real.sqrt (Na : ℝ) * Real.sqrt (Nb : ℝ) / (V : ℝ) +
        2 * primitiveBilinearQFactor (2 * V) * (Real.sqrt (Na : ℝ) + Real.sqrt (Nb : ℝ)) +
        4 * primitiveBilinearQFactor (2 * V) ^ 2 * (V : ℝ)) := by
  have hmean := sourceDyadicPrimitiveMaskedRectangularMean_scalar a
    (sourcePrimeIntervalUnitCoeff N 1 I) e Ma Mb Na Nb V hV S hS
  rw [sourceAuxiliaryUnitMask_primeInterval] at hmean
  refine hmean.trans ?_
  apply mul_le_mul_of_nonneg_right
  · exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (sourcePrimeIntervalUnitCoeff_energy_le N 1 I Mb Nb))
      (Real.sqrt_nonneg _)
  · have hc : 0 ≤ primitiveBilinearQFactor (2 * V) :=
      zero_le_one.trans (one_le_primitiveBilinearQFactor (2 * V))
    positivity

end GoldbachChowla
