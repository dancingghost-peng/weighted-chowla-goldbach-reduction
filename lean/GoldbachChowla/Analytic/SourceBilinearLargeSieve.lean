import ErdosStraus.BombieriVinogradov.Vaughan.HyperbolicCutoff

/-! High-conductor large-sieve bounds for arbitrary source rectangles.

The auxiliary unit mask is retained on each axis.  The prime axis below is
an actual finite prime-interval indicator, with the target and auxiliary
coprimality masks.  These are finite inequalities, with no distribution
estimate supplied as an input.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open BombieriVinogradov

namespace GoldbachChowla

def sourcePrimitiveNormalizedMean
    (F : (q : ℕ) → PrimitiveCharacter q → ℝ) (S : Finset ℕ) : ℝ :=
  ∑ q ∈ S, (1 / (q.totient : ℝ)) * ∑ χ : PrimitiveCharacter q, F q χ

theorem sourcePrimitiveNormalizedMean_le_weighted
    (F : (q : ℕ) → PrimitiveCharacter q → ℝ) (S : Finset ℕ) (R : ℕ)
    (hF : ∀ q χ, 0 ≤ F q χ) (hR : ∀ q ∈ S, R < q) :
    sourcePrimitiveNormalizedMean F S ≤
      (1 / ((R + 1 : ℕ) : ℝ)) *
        ∑ q ∈ S, ((q : ℝ) / (q.totient : ℝ)) *
          ∑ χ : PrimitiveCharacter q, F q χ := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  have hRq : ((R + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (hR q hq)
  have hRpos : (0 : ℝ) < ((R + 1 : ℕ) : ℝ) := by positivity
  have hratio : (1 : ℝ) ≤ (q : ℝ) / ((R + 1 : ℕ) : ℝ) :=
    (le_div_iff₀ hRpos).mpr (by simpa using hRq)
  have hw : (1 : ℝ) / (q.totient : ℝ) ≤
      (1 / ((R + 1 : ℕ) : ℝ)) * ((q : ℝ) / (q.totient : ℝ)) := by
    calc
      _ ≤ ((q : ℝ) / ((R + 1 : ℕ) : ℝ)) / (q.totient : ℝ) :=
        div_le_div_of_nonneg_right hratio (Nat.cast_nonneg _)
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_right hw (Finset.sum_nonneg fun χ _ => hF q χ)).trans_eq
    (by ring)

def sourcePrimitiveRectangularMean
    (a b : ℤ → ℂ) (Ma Mb : ℤ) (Na Nb : ℕ) (S : Finset ℕ) : ℝ :=
  sourcePrimitiveNormalizedMean (fun q χ =>
    ‖∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na), a m * χ.1 (m : ZMod q)‖ *
      ‖∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), b n * χ.1 (n : ZMod q)‖) S

theorem sourcePrimitiveRectangularMean_le
    (a b : ℤ → ℂ) (Ma Mb : ℤ) (Na Nb Q R : ℕ) (hQ : 0 < Q)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 Q) (hR : ∀ q ∈ S, R < q) :
    sourcePrimitiveRectangularMean a b Ma Mb Na Nb S ≤
      (1 / ((R + 1 : ℕ) : ℝ)) * rankOneRectangularLSRHS a b Ma Mb Na Nb Q := by
  have hw := sourcePrimitiveNormalizedMean_le_weighted
    (fun q χ =>
      ‖∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na), a m * χ.1 (m : ZMod q)‖ *
        ‖∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), b n * χ.1 (n : ZMod q)‖)
    S R (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hR
  change sourcePrimitiveRectangularMean a b Ma Mb Na Nb S ≤
    (1 / ((R + 1 : ℕ) : ℝ)) *
      rankOneRectangularWeightedPrimitiveMean a b Ma Mb Na Nb S at hw
  exact hw.trans (mul_le_mul_of_nonneg_left
    (rankOneRectangularWeightedPrimitiveMean_le a b Ma Mb Na Nb Q hQ S hS)
    (by positivity))

def sourceAuxiliaryUnitMask (a : ℤ → ℂ) (e : ℕ) (m : ℤ) : ℂ :=
  if m.toNat.Coprime e then a m else 0

theorem sourceAuxiliaryUnitMask_norm_sq_le (a : ℤ → ℂ) (e : ℕ) (m : ℤ) :
    ‖sourceAuxiliaryUnitMask a e m‖ ^ 2 ≤ ‖a m‖ ^ 2 := by
  unfold sourceAuxiliaryUnitMask
  split_ifs <;> simp

theorem sourceAuxiliaryUnitMask_energy_le
    (a : ℤ → ℂ) (e : ℕ) (M : ℤ) (T : ℕ) :
    (∑ m ∈ Finset.Icc (M + 1) (M + T), ‖sourceAuxiliaryUnitMask a e m‖ ^ 2) ≤
      ∑ m ∈ Finset.Icc (M + 1) (M + T), ‖a m‖ ^ 2 := by
  exact Finset.sum_le_sum fun m _ => sourceAuxiliaryUnitMask_norm_sq_le a e m

theorem sourceAuxiliaryUnitMask_rankOneRHS_le
    (a b : ℤ → ℂ) (e : ℕ) (Ma Mb : ℤ) (Na Nb Q : ℕ) (hQ : 0 < Q) :
    rankOneRectangularLSRHS (sourceAuxiliaryUnitMask a e) (sourceAuxiliaryUnitMask b e)
        Ma Mb Na Nb Q ≤ rankOneRectangularLSRHS a b Ma Mb Na Nb Q := by
  have hδ : (0 : ℝ) < 1 / (Q : ℝ) ^ 2 := by positivity
  have hNa := largeSieveBound_nonneg Na hδ
  have hNb := largeSieveBound_nonneg Nb hδ
  unfold rankOneRectangularLSRHS
  exact mul_le_mul
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (sourceAuxiliaryUnitMask_energy_le a e Ma Na) hNa))
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (sourceAuxiliaryUnitMask_energy_le b e Mb Nb) hNb))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem sourcePrimitiveMaskedRectangularMean_le
    (a b : ℤ → ℂ) (e : ℕ) (Ma Mb : ℤ) (Na Nb Q R : ℕ) (hQ : 0 < Q)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 Q) (hR : ∀ q ∈ S, R < q) :
    sourcePrimitiveRectangularMean (sourceAuxiliaryUnitMask a e)
        (sourceAuxiliaryUnitMask b e) Ma Mb Na Nb S ≤
      (1 / ((R + 1 : ℕ) : ℝ)) * rankOneRectangularLSRHS a b Ma Mb Na Nb Q := by
  exact (sourcePrimitiveRectangularMean_le _ _ Ma Mb Na Nb Q R hQ S hS hR).trans
    (mul_le_mul_of_nonneg_left
      (sourceAuxiliaryUnitMask_rankOneRHS_le a b e Ma Mb Na Nb Q hQ) (by positivity))

def sourcePrimeIntervalUnitCoeff (N e : ℕ) (I : Finset ℕ) (p : ℤ) : ℂ :=
  if p.toNat ∈ I ∧ p.toNat.Prime ∧ p.toNat.Coprime N ∧ p.toNat.Coprime e
    then 1 else 0

theorem sourcePrimeIntervalUnitCoeff_norm_sq_le (N e : ℕ) (I : Finset ℕ) (p : ℤ) :
    ‖sourcePrimeIntervalUnitCoeff N e I p‖ ^ 2 ≤ 1 := by
  unfold sourcePrimeIntervalUnitCoeff
  split_ifs <;> norm_num

theorem sourcePrimeIntervalUnitCoeff_energy_le
    (N e : ℕ) (I : Finset ℕ) (M : ℤ) (T : ℕ) :
    (∑ p ∈ Finset.Icc (M + 1) (M + T), ‖sourcePrimeIntervalUnitCoeff N e I p‖ ^ 2) ≤
      (T : ℝ) := by
  calc
    _ ≤ ∑ _p ∈ Finset.Icc (M + 1) (M + T), (1 : ℝ) :=
      Finset.sum_le_sum fun p _ => sourcePrimeIntervalUnitCoeff_norm_sq_le N e I p
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      norm_cast
      rw [Int.card_Icc]
      have h : M + (T : ℤ) + 1 - (M + 1) = (T : ℤ) := by ring
      rw [h, Int.toNat_natCast]

/-- The prime axis is an actual prime indicator, including both unit masks.
The left axis may carry any coefficients; its auxiliary mask is retained. -/
theorem sourcePrimitivePrimeIntervalMean_le
    (a : ℤ → ℂ) (N e : ℕ) (I : Finset ℕ) (Ma Mb : ℤ)
    (Na Nb Q R : ℕ) (hQ : 0 < Q) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 Q) (hR : ∀ q ∈ S, R < q) :
    sourcePrimitiveRectangularMean (sourceAuxiliaryUnitMask a e)
        (sourcePrimeIntervalUnitCoeff N e I) Ma Mb Na Nb S ≤
      (1 / ((R + 1 : ℕ) : ℝ)) *
        (Real.sqrt (largeSieveBound Na (1 / (Q : ℝ) ^ 2) *
            ∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na), ‖a m‖ ^ 2) *
          Real.sqrt (largeSieveBound Nb (1 / (Q : ℝ) ^ 2) * (Nb : ℝ))) := by
  have hδ : (0 : ℝ) < 1 / (Q : ℝ) ^ 2 := by positivity
  have hNa := largeSieveBound_nonneg Na hδ
  have hNb := largeSieveBound_nonneg Nb hδ
  refine (sourcePrimitiveRectangularMean_le _ _ Ma Mb Na Nb Q R hQ S hS hR).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold rankOneRectangularLSRHS
  exact mul_le_mul
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (sourceAuxiliaryUnitMask_energy_le a e Ma Na) hNa))
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (sourcePrimeIntervalUnitCoeff_energy_le N e I Mb Nb) hNb))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem sourceDyadicPrimitivePrimeIntervalMean_le
    (a : ℤ → ℂ) (N e : ℕ) (I : Finset ℕ) (Ma Mb : ℤ)
    (Na Nb V : ℕ) (hV : 0 < V) (S : Finset ℕ)
    (hS : S ⊆ Finset.Ioc V (2 * V)) :
    sourcePrimitiveRectangularMean (sourceAuxiliaryUnitMask a e)
        (sourcePrimeIntervalUnitCoeff N e I) Ma Mb Na Nb S ≤
      (1 / ((V + 1 : ℕ) : ℝ)) *
        (Real.sqrt (largeSieveBound Na (1 / ((2 * V : ℕ) : ℝ) ^ 2) *
            ∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na), ‖a m‖ ^ 2) *
          Real.sqrt (largeSieveBound Nb (1 / ((2 * V : ℕ) : ℝ) ^ 2) * (Nb : ℝ))) := by
  apply sourcePrimitivePrimeIntervalMean_le a N e I Ma Mb Na Nb (2 * V) V (by omega) S
  · intro q hq
    obtain ⟨hqV, hq2V⟩ := Finset.mem_Ioc.mp (hS hq)
    exact Finset.mem_Icc.mpr ⟨by omega, hq2V⟩
  · intro q hq
    exact (Finset.mem_Ioc.mp (hS hq)).1

end GoldbachChowla
