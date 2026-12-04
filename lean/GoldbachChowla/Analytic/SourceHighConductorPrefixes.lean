import GoldbachChowla.Analytic.SourceBilinearPrefixes
import GoldbachChowla.Analytic.SourceHighConductorDyadic

/-! Genuine maximal product prefixes on one high-conductor block.

The actual prime-product and prime-indicator coefficients retain their
target and auxiliary masks.  The Perron maximum may vary with the
primitive character.  The containing intervals are `[1, Na]` and
`[1, Nb]`; their whole Cartesian product is bounded by `M`.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open BombieriVinogradov

namespace GoldbachChowla

def sourcePrefixKernelFactor (M : ℕ) : ℝ :=
  1 / 2 + (14 * Real.log (M : ℝ) + 4) / Real.pi

theorem sourcePrefixKernelFactor_nonneg (M : ℕ) :
    0 ≤ sourcePrefixKernelFactor M := by
  have hlog := Real.log_natCast_nonneg M
  unfold sourcePrefixKernelFactor
  positivity

private theorem source_prefix_integer_interval_card (M : ℤ) (T : ℕ) :
    (Finset.Icc (M + 1) (M + T)).card = T := by
  rw [Int.card_Icc]
  have heq : M + (T : ℤ) + 1 - (M + 1) = (T : ℤ) := by ring
  rw [heq, Int.toNat_natCast]

theorem sourceAuxiliaryUnitMask_norm_le (a : ℤ → ℂ) (e : ℕ) (m : ℤ) :
    ‖sourceAuxiliaryUnitMask a e m‖ ≤ ‖a m‖ := by
  unfold sourceAuxiliaryUnitMask
  split_ifs <;> simp

theorem sourcePrimeIntervalUnitCoeff_norm_le_one
    (N e : ℕ) (J : Finset ℕ) (m : ℤ) :
    ‖sourcePrimeIntervalUnitCoeff N e J m‖ ≤ 1 := by
  unfold sourcePrimeIntervalUnitCoeff
  split_ifs <;> norm_num

theorem sourcePrimeBoxCoeff_l1_le {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop) (Ma : ℤ) (Na : ℕ) :
    (∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na), ‖sourcePrimeBoxCoeff I P m‖) ≤
      (k.factorial : ℝ) * Na := by
  calc
    _ ≤ ∑ _m ∈ Finset.Icc (Ma + 1) (Ma + Na), (k.factorial : ℝ) :=
      Finset.sum_le_sum (fun m _ => sourcePrimeBoxCoeff_norm_le I P m)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, source_prefix_integer_interval_card]
      ring

theorem sourceMaskedPrimeBoxCoeff_l1_le {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop)
    (e : ℕ) (Ma : ℤ) (Na : ℕ) :
    (∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na),
      ‖sourceAuxiliaryUnitMask (sourcePrimeBoxCoeff I P) e m‖) ≤
        (k.factorial : ℝ) * Na := by
  exact (Finset.sum_le_sum (fun m _ =>
    sourceAuxiliaryUnitMask_norm_le (sourcePrimeBoxCoeff I P) e m)).trans
      (sourcePrimeBoxCoeff_l1_le I P Ma Na)

theorem sourcePrimeIntervalUnitCoeff_l1_le
    (N e : ℕ) (J : Finset ℕ) (Mb : ℤ) (Nb : ℕ) :
    (∑ p ∈ Finset.Icc (Mb + 1) (Mb + Nb),
      ‖sourcePrimeIntervalUnitCoeff N e J p‖) ≤ (Nb : ℝ) := by
  calc
    _ ≤ ∑ _p ∈ Finset.Icc (Mb + 1) (Mb + Nb), (1 : ℝ) :=
      Finset.sum_le_sum (fun p _ => sourcePrimeIntervalUnitCoeff_norm_le_one N e J p)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, source_prefix_integer_interval_card]
      simp

theorem sourcePrimeProduct_rectangularCoefficientL1_le {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop)
    (N e : ℕ) (J : Finset ℕ) (Ma Mb : ℤ) (Na Nb : ℕ) :
    rectangularCoefficientL1 (sourceAuxiliaryUnitMask (sourcePrimeBoxCoeff I P) e)
      (sourcePrimeIntervalUnitCoeff N e J) Ma Mb Na Nb ≤
        (k.factorial : ℝ) * Na * Nb := by
  unfold rectangularCoefficientL1
  exact mul_le_mul (sourceMaskedPrimeBoxCoeff_l1_le I P e Ma Na)
    (sourcePrimeIntervalUnitCoeff_l1_le N e J Mb Nb)
    (by positivity) (by positivity)

theorem sourcePrimeProduct_rankOneRHS_le {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop)
    (N e : ℕ) (J : Finset ℕ) (Ma Mb : ℤ) (Na Nb Q : ℕ) (hQ : 0 < Q) :
    rankOneRectangularLSRHS (sourceAuxiliaryUnitMask (sourcePrimeBoxCoeff I P) e)
        (sourcePrimeIntervalUnitCoeff N e J) Ma Mb Na Nb Q ≤
      ((k.factorial : ℝ) * Real.sqrt (Na : ℝ) * Real.sqrt (Nb : ℝ)) *
        ((Real.sqrt (Na : ℝ) + primitiveBilinearQFactor Q * Q) *
          (Real.sqrt (Nb : ℝ) + primitiveBilinearQFactor Q * Q)) := by
  have ha := (Real.sqrt_le_sqrt
    (sourceAuxiliaryUnitMask_energy_le (sourcePrimeBoxCoeff I P) e Ma Na)).trans
      (sourcePrimeBoxCoeff_energy_sqrt_le I P Ma Na)
  have hb := Real.sqrt_le_sqrt (sourcePrimeIntervalUnitCoeff_energy_le N e J Mb Nb)
  have henergy := mul_le_mul ha hb (Real.sqrt_nonneg _) (by positivity)
  have hc : 0 ≤ primitiveBilinearQFactor Q :=
    zero_le_one.trans (one_le_primitiveBilinearQFactor Q)
  exact (sourceRankOneLSRHS_le_energy_majorant _ _ Ma Mb Na Nb Q hQ).trans
    (mul_le_mul_of_nonneg_right henergy (by positivity))

theorem sourceDyadicPrimeProduct_rankOneRHS_normalized_le {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop)
    (N e : ℕ) (J : Finset ℕ) (Ma Mb : ℤ) (Na Nb V : ℕ) (hV : 0 < V) :
    (1 / ((V + 1 : ℕ) : ℝ)) *
      rankOneRectangularLSRHS (sourceAuxiliaryUnitMask (sourcePrimeBoxCoeff I P) e)
        (sourcePrimeIntervalUnitCoeff N e J) Ma Mb Na Nb (2 * V) ≤
      ((k.factorial : ℝ) * Real.sqrt (Na : ℝ) * Real.sqrt (Nb : ℝ)) *
        sourceHighConductorCellScalar Na Nb V := by
  let E : ℝ := (k.factorial : ℝ) * Real.sqrt (Na : ℝ) * Real.sqrt (Nb : ℝ)
  let A : ℝ := Real.sqrt (Na : ℝ)
  let B : ℝ := Real.sqrt (Nb : ℝ)
  let c : ℝ := primitiveBilinearQFactor (2 * V)
  have hc : 0 ≤ c := zero_le_one.trans (one_le_primitiveBilinearQFactor (2 * V))
  have hVr : (0 : ℝ) < V := by exact_mod_cast hV
  have hinv : (1 : ℝ) / ((V + 1 : ℕ) : ℝ) ≤ 1 / (V : ℝ) :=
    div_le_div_of_nonneg_left zero_le_one hVr (by norm_num)
  have hRHS := sourcePrimeProduct_rankOneRHS_le I P N e J Ma Mb Na Nb (2 * V) (by omega)
  calc
    _ ≤ (1 / ((V + 1 : ℕ) : ℝ)) *
        (E * ((A + c * ((2 * V : ℕ) : ℝ)) * (B + c * ((2 * V : ℕ) : ℝ)))) :=
      mul_le_mul_of_nonneg_left hRHS (by positivity)
    _ ≤ (1 / (V : ℝ)) *
        (E * ((A + c * ((2 * V : ℕ) : ℝ)) * (B + c * ((2 * V : ℕ) : ℝ)))) :=
      mul_le_mul_of_nonneg_right hinv (by dsimp [E, A, B]; positivity)
    _ = E * sourceHighConductorCellScalar Na Nb V := by
      unfold sourceHighConductorCellScalar
      dsimp only [A, B, c]
      push_cast
      field_simp [hVr.ne']
      ring

theorem sourceDyadicPrimitiveFamilyMass_le (V : ℕ) (hV : 0 < V)
    (S : Finset ℕ) (hS : S ⊆ Finset.Ioc V (2 * V)) :
    weightedPrimitiveFamilyMass S ≤ 3 * (V : ℝ) ^ 2 := by
  have hIcc : S ⊆ Finset.Icc 1 (2 * V) := by
    intro f hf
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp (hS hf)
    exact Finset.mem_Icc.mpr ⟨by omega, hhi⟩
  refine (weightedPrimitiveFamilyMass_le_triangular (2 * V) S hIcc).trans ?_
  push_cast
  have hVr : (1 : ℝ) ≤ V := by exact_mod_cast hV
  nlinarith

/-- A genuine maximum over every `Y ≤ H`, not a fixed-prefix estimate.
Only containing-rectangle geometry is assumed. `J` may be any finite mask;
no low-conductor Siegel-Walfisz theorem is used on it here. -/
theorem sourceDyadicPrimeProductPrefixMean_le {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop)
    (N e : ℕ) (J : Finset ℕ) (Na Nb V H M : ℕ)
    (hNa : 0 < Na) (hNb : 0 < Nb) (hV : 0 < V)
    (hM : 3 ≤ M) (hHM : H ≤ M) (hprod : Na * Nb ≤ M)
    (S : Finset ℕ) (hS : S ⊆ Finset.Ioc V (2 * V)) :
    sourcePrimitiveRectangularPrefixMean
      (sourceAuxiliaryUnitMask (sourcePrimeBoxCoeff I P) e)
      (sourcePrimeIntervalUnitCoeff N e J) H 0 0 Na Nb S ≤
        sourcePrefixKernelFactor M *
          (((k.factorial : ℝ) * Real.sqrt (Na : ℝ) * Real.sqrt (Nb : ℝ)) *
            sourceHighConductorCellScalar Na Nb V) +
        (24 / (Real.pi * (M : ℝ))) * (k.factorial : ℝ) * Na * Nb * V := by
  have hNaM : Na ≤ M := by
    calc
      Na = Na * 1 := by simp
      _ ≤ Na * Nb := Nat.mul_le_mul_left Na hNb
      _ ≤ M := hprod
  have hNbM : Nb ≤ M := by
    calc
      Nb = 1 * Nb := by simp
      _ ≤ Na * Nb := Nat.mul_le_mul_right Nb hNa
      _ ≤ M := hprod
  have hIcc : S ⊆ Finset.Icc 1 (2 * V) := by
    intro f hf
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp (hS hf)
    exact Finset.mem_Icc.mpr ⟨by omega, hhi⟩
  have hraw := sourcePrimitiveRectangularPrefixMean_le
    (sourceAuxiliaryUnitMask (sourcePrimeBoxCoeff I P) e)
    (sourcePrimeIntervalUnitCoeff N e J) 0 0 Na Nb (2 * V) V H M (by omega) S hIcc
    (fun f hf => (Finset.mem_Ioc.mp (hS hf)).1) hM hHM
    (by intro m hm; simpa only [zero_add] using (Finset.mem_Icc.mp hm).1)
    (by
      intro m hm
      have hmhi : m ≤ (Na : ℤ) := by simpa only [zero_add] using (Finset.mem_Icc.mp hm).2
      exact hmhi.trans (by exact_mod_cast hNaM))
    (by intro n hn; simpa only [zero_add] using (Finset.mem_Icc.mp hn).1)
    (by
      intro n hn
      have hnhi : n ≤ (Nb : ℤ) := by simpa only [zero_add] using (Finset.mem_Icc.mp hn).2
      exact hnhi.trans (by exact_mod_cast hNbM))
    (by
      intro m hm n hn
      have hm1 : (1 : ℤ) ≤ m := by simpa only [zero_add] using (Finset.mem_Icc.mp hm).1
      have hn1 : (1 : ℤ) ≤ n := by simpa only [zero_add] using (Finset.mem_Icc.mp hn).1
      exact mul_pos (by omega) (by omega))
    (by
      intro m hm n hn
      have hm1 : (1 : ℤ) ≤ m := by simpa only [zero_add] using (Finset.mem_Icc.mp hm).1
      have hn1 : (1 : ℤ) ≤ n := by simpa only [zero_add] using (Finset.mem_Icc.mp hn).1
      have hmhi : m ≤ (Na : ℤ) := by simpa only [zero_add] using (Finset.mem_Icc.mp hm).2
      have hnhi : n ≤ (Nb : ℤ) := by simpa only [zero_add] using (Finset.mem_Icc.mp hn).2
      calc
        m * n ≤ (Na : ℤ) * (Nb : ℤ) := mul_le_mul hmhi hnhi (by omega) (by positivity)
        _ ≤ (M : ℤ) := by exact_mod_cast hprod)
  have hmain := mul_le_mul_of_nonneg_left
    (sourceDyadicPrimeProduct_rankOneRHS_normalized_le I P N e J 0 0 Na Nb V hV)
    (sourcePrefixKernelFactor_nonneg M)
  have hL1 := sourcePrimeProduct_rectangularCoefficientL1_le I P N e J 0 0 Na Nb
  have hmass := sourceDyadicPrimitiveFamilyMass_le V hV S hS
  have hVr : (0 : ℝ) < V := by exact_mod_cast hV
  have hMr : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hinv : (1 : ℝ) / ((V + 1 : ℕ) : ℝ) ≤ 1 / (V : ℝ) :=
    div_le_div_of_nonneg_left zero_le_one hVr (by norm_num)
  have hresidual : (1 / ((V + 1 : ℕ) : ℝ)) *
      ((8 / (Real.pi * (M : ℝ))) *
        rectangularCoefficientL1 (sourceAuxiliaryUnitMask (sourcePrimeBoxCoeff I P) e)
          (sourcePrimeIntervalUnitCoeff N e J) 0 0 Na Nb * weightedPrimitiveFamilyMass S) ≤
      (24 / (Real.pi * (M : ℝ))) * (k.factorial : ℝ) * Na * Nb * V := by
    have hmass0 : 0 ≤ weightedPrimitiveFamilyMass S := by
      unfold weightedPrimitiveFamilyMass
      positivity
    have hL10 : 0 ≤ rectangularCoefficientL1
        (sourceAuxiliaryUnitMask (sourcePrimeBoxCoeff I P) e)
        (sourcePrimeIntervalUnitCoeff N e J) 0 0 Na Nb := by
      unfold rectangularCoefficientL1
      positivity
    calc
      _ ≤ (1 / (V : ℝ)) *
          ((8 / (Real.pi * (M : ℝ))) *
            ((k.factorial : ℝ) * Na * Nb) * (3 * (V : ℝ) ^ 2)) := by
        gcongr
      _ = _ := by field_simp [hVr.ne', hMr.ne', Real.pi_ne_zero]; ring
  have hmain' : (1 / ((V + 1 : ℕ) : ℝ)) *
      (sourcePrefixKernelFactor M *
        rankOneRectangularLSRHS (sourceAuxiliaryUnitMask (sourcePrimeBoxCoeff I P) e)
          (sourcePrimeIntervalUnitCoeff N e J) 0 0 Na Nb (2 * V)) ≤
      sourcePrefixKernelFactor M *
        (((k.factorial : ℝ) * Real.sqrt (Na : ℝ) * Real.sqrt (Nb : ℝ)) *
          sourceHighConductorCellScalar Na Nb V) := by
    convert hmain using 1 <;> ring
  exact hraw.trans ((le_of_eq (mul_add _ _ _)).trans (add_le_add hmain' hresidual))

end GoldbachChowla
