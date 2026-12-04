import GoldbachChowla.Analytic.SourceBilinearPrefixes
import GoldbachChowla.Analytic.SourceConductorDecomposition
import ErdosStraus.BombieriVinogradov.Reduction.ConductorSplit

/-! Character transport for genuine finite hyperbolic prefixes.  The
cofactor mask is retained separately on both axes, inside the same
product cutoff.  No factorization into two independent axis sums occurs. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open BombieriVinogradov

namespace GoldbachChowla

def sourceRectangularPrefixCharacterSum (a b : ℤ → ℂ) (Y : ℕ)
    (Ma Mb : ℤ) (Na Nb : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na),
    ∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb),
      a m * b n * χ ((m.toNat * n.toNat : ℕ) : ZMod q) *
        (if m.toNat * n.toNat ≤ Y then 1 else 0)

def sourceRectangularPrefixCharacterMax (a b : ℤ → ℂ) (H : ℕ)
    (Ma Mb : ℤ) (Na Nb : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℝ :=
  Real.sqrt (((Finset.range (H + 1)).image fun Y =>
    ‖sourceRectangularPrefixCharacterSum a b Y Ma Mb Na Nb χ‖ ^ 2).max' (by simp))

theorem sourceRectangularPrefixCharacterMax_nonneg (a b : ℤ → ℂ) (H : ℕ)
    (Ma Mb : ℤ) (Na Nb : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    0 ≤ sourceRectangularPrefixCharacterMax a b H Ma Mb Na Nb χ := Real.sqrt_nonneg _

theorem sourceRectangularPrefixCharacterSum_norm_le_max (a b : ℤ → ℂ) (H Y : ℕ)
    (hY : Y ≤ H) (Ma Mb : ℤ) (Na Nb : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖sourceRectangularPrefixCharacterSum a b Y Ma Mb Na Nb χ‖ ≤
      sourceRectangularPrefixCharacterMax a b H Ma Mb Na Nb χ := by
  have h := Finset.le_max'
    ((Finset.range (H + 1)).image fun y =>
      ‖sourceRectangularPrefixCharacterSum a b y Ma Mb Na Nb χ‖ ^ 2)
    (‖sourceRectangularPrefixCharacterSum a b Y Ma Mb Na Nb χ‖ ^ 2)
    (Finset.mem_image.mpr ⟨Y, Finset.mem_range.mpr (by omega), rfl⟩)
  have hs := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (norm_nonneg _)] at hs
  exact hs

theorem sourceCharacter_nat_eq_primitive_cofactor_mask {q : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) (n : ℕ) :
    χ (n : ZMod q) = if n.Coprime (q / χ.conductor)
      then χ.primitiveCharacter (n : ZMod χ.conductor) else 0 := by
  have h := finiteCharacterSum_primitive_cofactor_mask {n} (fun _ => (1 : ℂ)) hq χ
  simpa only [finiteCharacterSum, Finset.sum_singleton, one_mul, ite_mul,
    zero_mul, mul_one] using h

theorem sourceRectangularPrefixCharacterSum_primitive_cofactor_mask
    (a b : ℤ → ℂ) (Y : ℕ) (Ma Mb : ℤ) (Na Nb : ℕ)
    {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) :
    sourceRectangularPrefixCharacterSum a b Y Ma Mb Na Nb χ =
      sourceRectangularPrefixCharacterSum
        (sourceAuxiliaryUnitMask a (q / χ.conductor))
        (sourceAuxiliaryUnitMask b (q / χ.conductor))
        Y Ma Mb Na Nb χ.primitiveCharacter := by
  unfold sourceRectangularPrefixCharacterSum
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  rw [sourceCharacter_nat_eq_primitive_cofactor_mask hq χ]
  by_cases hm : m.toNat.Coprime (q / χ.conductor)
  · by_cases hn : n.toNat.Coprime (q / χ.conductor)
    · have hmn := Nat.coprime_mul_iff_left.mpr ⟨hm, hn⟩
      simp only [sourceAuxiliaryUnitMask, if_pos hm, if_pos hn, if_pos hmn]
    · have hmn : ¬ (m.toNat * n.toNat).Coprime (q / χ.conductor) :=
        fun h => hn (Nat.coprime_mul_iff_left.mp h).2
      simp only [sourceAuxiliaryUnitMask, if_neg hn, if_neg hmn, mul_zero, zero_mul]
  · have hmn : ¬ (m.toNat * n.toNat).Coprime (q / χ.conductor) :=
      fun h => hm (Nat.coprime_mul_iff_left.mp h).1
    simp only [sourceAuxiliaryUnitMask, if_neg hm, if_neg hmn, mul_zero, zero_mul]

theorem sourceRectangularPrefixCharacterSum_eq_sharp
    (a b : ℤ → ℂ) (Y : ℕ) (Ma Mb : ℤ) (Na Nb q : ℕ) (ψ : PrimitiveCharacter q)
    (hm : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), 0 ≤ m)
    (hn : ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), 0 ≤ n) :
    sourceRectangularPrefixCharacterSum a b Y Ma Mb Na Nb ψ.val =
      rectangularSharpHyperbolicCharacterSum a b Y Ma Mb Na Nb q ψ := by
  unfold sourceRectangularPrefixCharacterSum rectangularSharpHyperbolicCharacterSum
  apply Finset.sum_congr rfl
  intro m hmem
  apply Finset.sum_congr rfl
  intro n hnmem
  have hprod : ((m.toNat * n.toNat : ℕ) : ℤ) = m * n := by
    simp only [Nat.cast_mul, Int.toNat_of_nonneg (hm m hmem),
      Int.toNat_of_nonneg (hn n hnmem)]
  have hcast : ((m.toNat * n.toNat : ℕ) : ZMod q) = ((m * n : ℤ) : ZMod q) := by
    have h := congrArg (fun z : ℤ => (z : ZMod q)) hprod
    simpa only [Int.cast_natCast] using h
  have hcut : m.toNat * n.toNat ≤ Y ↔ m * n ≤ (Y : ℤ) := by
    rw [← hprod]
    exact_mod_cast (Iff.rfl : m.toNat * n.toNat ≤ Y ↔ m.toNat * n.toNat ≤ Y)
  simp only [hcast, hcut]

theorem sourceRectangularPrefixCharacterMax_eq_primitive_cofactor_mask
    (a b : ℤ → ℂ) (H : ℕ) (Ma Mb : ℤ) (Na Nb : ℕ)
    {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q)
    (hm : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), 0 ≤ m)
    (hn : ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), 0 ≤ n) :
    sourceRectangularPrefixCharacterMax a b H Ma Mb Na Nb χ =
      rectangularSharpHyperbolicPrefixMaxAmplitudeUpTo
        (sourceAuxiliaryUnitMask a (q / χ.conductor))
        (sourceAuxiliaryUnitMask b (q / χ.conductor)) H Ma Mb Na Nb χ.conductor
        (conductorPrimitiveCharacter χ) := by
  unfold sourceRectangularPrefixCharacterMax rectangularSharpHyperbolicPrefixMaxAmplitudeUpTo
    rectangularSharpHyperbolicPrefixMaxSquareUpTo
  congr 1
  congr 1
  apply Finset.image_congr
  intro Y hY
  dsimp only
  rw [sourceRectangularPrefixCharacterSum_primitive_cofactor_mask a b Y Ma Mb Na Nb hq χ]
  simpa only [conductorPrimitiveCharacter] using congrArg (fun z : ℂ => ‖z‖ ^ 2)
    (sourceRectangularPrefixCharacterSum_eq_sharp _ _ Y Ma Mb Na Nb χ.conductor
      (conductorPrimitiveCharacter χ) hm hn)

theorem sourceRectangularPrefixCharacters_eq_conductor_sum
    (a b : ℤ → ℂ) (H : ℕ) (Ma Mb : ℤ) (Na Nb q : ℕ) (hq : 0 < q)
    (hm : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), 0 ≤ m)
    (hn : ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), 0 ≤ n) :
    (∑ χ ∈ nonprincipalCharacters q,
      sourceRectangularPrefixCharacterMax a b H Ma Mb Na Nb χ) =
      ∑ f ∈ nonprincipalConductors q, ∑ ψ : PrimitiveCharacter f,
        rectangularSharpHyperbolicPrefixMaxAmplitudeUpTo
          (sourceAuxiliaryUnitMask a (q / f)) (sourceAuxiliaryUnitMask b (q / f))
          H Ma Mb Na Nb f ψ := by
  calc
    _ = ∑ χ ∈ nonprincipalCharacters q,
        rectangularSharpHyperbolicPrefixMaxAmplitudeUpTo
          (sourceAuxiliaryUnitMask a (q / χ.conductor))
          (sourceAuxiliaryUnitMask b (q / χ.conductor)) H Ma Mb Na Nb χ.conductor
          (conductorPrimitiveCharacter χ) := by
      apply Finset.sum_congr rfl
      intro χ hχ
      exact sourceRectangularPrefixCharacterMax_eq_primitive_cofactor_mask
        a b H Ma Mb Na Nb hq χ hm hn
    _ = _ := sum_nonprincipal_by_conductor hq (fun f ψ =>
      rectangularSharpHyperbolicPrefixMaxAmplitudeUpTo
        (sourceAuxiliaryUnitMask a (q / f)) (sourceAuxiliaryUnitMask b (q / f))
        H Ma Mb Na Nb f ψ)

/-- Exact reindexing of all nonprincipal conductor pairs, with the
cofactor and its actual cutoff `Q/e` retained in every summand. -/
theorem sourceSum_conductors_eq_cofactors (Q : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ f ∈ nonprincipalConductors q, F (q / f) f) =
      ∑ e ∈ Finset.Icc 1 Q, ∑ f ∈ Finset.Icc 2 (Q / e), F e f := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_bij (fun z hz => (⟨z.1 / z.2, z.2⟩ : Σ _ : ℕ, ℕ))
  · intro z hz
    obtain ⟨hq, hf⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hfd, hf2⟩ := Finset.mem_filter.mp hf
    have hqpos := (Finset.mem_Icc.mp hq).1
    have hfdiv := (Nat.mem_divisors.mp hfd).1
    have hfpos : 0 < z.2 := by omega
    have hepos := Nat.div_pos (Nat.le_of_dvd hqpos hfdiv) hfpos
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨hepos,
      (Nat.div_le_self z.1 z.2).trans (Finset.mem_Icc.mp hq).2⟩, ?_⟩
    apply Finset.mem_Icc.mpr
    refine ⟨hf2, (Nat.le_div_iff_mul_le hepos).mpr ?_⟩
    rw [Nat.mul_div_cancel' hfdiv]
    exact (Finset.mem_Icc.mp hq).2
  · intro z hz w hw h
    obtain ⟨hzq, hzf⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hwq, hwf⟩ := Finset.mem_sigma.mp hw
    have hzd := (Nat.mem_divisors.mp (Finset.mem_filter.mp hzf).1).1
    have hwd := (Nat.mem_divisors.mp (Finset.mem_filter.mp hwf).1).1
    have hmul := congrArg (fun p : Σ _ : ℕ, ℕ => p.2 * p.1) h
    have hsecond := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) h
    have hfirst : z.1 = w.1 := by
      simpa only [Nat.mul_div_cancel' hzd, Nat.mul_div_cancel' hwd] using hmul
    cases z
    cases w
    simp_all
  · intro z hz
    obtain ⟨he, hf⟩ := Finset.mem_sigma.mp hz
    obtain ⟨he1, heQ⟩ := Finset.mem_Icc.mp he
    obtain ⟨hf2, hfQ⟩ := Finset.mem_Icc.mp hf
    have hfpos : 0 < z.2 := by omega
    refine ⟨⟨z.1 * z.2, z.2⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨Nat.mul_pos he1 hfpos,
        by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le he1).mp hfQ⟩
    · exact Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨dvd_mul_left z.2 z.1, (Nat.mul_pos he1 hfpos).ne'⟩, hf2⟩
    · simp only [Nat.mul_div_cancel _ hfpos]
  · intro z hz
    rfl

theorem sourceRectangularPrefixCharacters_normalized_le_cofactors
    (a b : ℤ → ℂ) (H : ℕ) (Ma Mb : ℤ) (Na Nb q : ℕ) (hq : 0 < q)
    (hm : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), 0 ≤ m)
    (hn : ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), 0 ≤ n) :
    (1 / (q.totient : ℝ)) * (∑ χ ∈ nonprincipalCharacters q,
      sourceRectangularPrefixCharacterMax a b H Ma Mb Na Nb χ) ≤
      ∑ f ∈ nonprincipalConductors q,
        (1 / ((q / f).totient : ℝ)) * (1 / (f.totient : ℝ)) *
          ∑ ψ : PrimitiveCharacter f, rectangularSharpHyperbolicPrefixMaxAmplitudeUpTo
            (sourceAuxiliaryUnitMask a (q / f)) (sourceAuxiliaryUnitMask b (q / f))
            H Ma Mb Na Nb f ψ := by
  rw [sourceRectangularPrefixCharacters_eq_conductor_sum a b H Ma Mb Na Nb q hq hm hn,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro f hf
  have hfdiv := (Nat.mem_divisors.mp (Finset.mem_filter.mp hf).1).1
  have hfpos : 0 < f := by have := (Finset.mem_filter.mp hf).2; omega
  have hepos := Nat.div_pos (Nat.le_of_dvd hq hfdiv) hfpos
  have hw := multiple_inv_totient_le_product f (q / f) hfpos hepos
  rw [Nat.mul_div_cancel' hfdiv] at hw
  have hnon : 0 ≤ ∑ ψ : PrimitiveCharacter f,
      rectangularSharpHyperbolicPrefixMaxAmplitudeUpTo
        (sourceAuxiliaryUnitMask a (q / f)) (sourceAuxiliaryUnitMask b (q / f))
        H Ma Mb Na Nb f ψ := Finset.sum_nonneg (fun ψ hψ => Real.sqrt_nonneg _)
  calc
    _ ≤ ((1 / (f.totient : ℝ)) * (1 / ((q / f).totient : ℝ))) *
        ∑ ψ : PrimitiveCharacter f, rectangularSharpHyperbolicPrefixMaxAmplitudeUpTo
          (sourceAuxiliaryUnitMask a (q / f)) (sourceAuxiliaryUnitMask b (q / f))
          H Ma Mb Na Nb f ψ := by
      simpa only [one_div] using mul_le_mul_of_nonneg_right hw hnon
    _ = _ := by ring

theorem sourceRectangularPrefixCharacters_sum_le_cofactors
    (a b : ℤ → ℂ) (H Q : ℕ) (Ma Mb : ℤ) (Na Nb : ℕ)
    (hm : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), 0 ≤ m)
    (hn : ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), 0 ≤ n) :
    (∑ q ∈ Finset.Icc 1 Q, (1 / (q.totient : ℝ)) *
      ∑ χ ∈ nonprincipalCharacters q,
        sourceRectangularPrefixCharacterMax a b H Ma Mb Na Nb χ) ≤
      ∑ e ∈ Finset.Icc 1 Q, (1 / (e.totient : ℝ)) *
        sourcePrimitiveRectangularPrefixMean (sourceAuxiliaryUnitMask a e)
          (sourceAuxiliaryUnitMask b e) H Ma Mb Na Nb (Finset.Icc 2 (Q / e)) := by
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ f ∈ nonprincipalConductors q,
        (1 / ((q / f).totient : ℝ)) * (1 / (f.totient : ℝ)) *
          ∑ ψ : PrimitiveCharacter f, rectangularSharpHyperbolicPrefixMaxAmplitudeUpTo
            (sourceAuxiliaryUnitMask a (q / f)) (sourceAuxiliaryUnitMask b (q / f))
            H Ma Mb Na Nb f ψ := by
      apply Finset.sum_le_sum
      intro q hq
      exact sourceRectangularPrefixCharacters_normalized_le_cofactors
        a b H Ma Mb Na Nb q (Finset.mem_Icc.mp hq).1 hm hn
    _ = _ := by
      rw [sourceSum_conductors_eq_cofactors Q (fun e f =>
        (1 / (e.totient : ℝ)) * (1 / (f.totient : ℝ)) *
          ∑ ψ : PrimitiveCharacter f, rectangularSharpHyperbolicPrefixMaxAmplitudeUpTo
            (sourceAuxiliaryUnitMask a e) (sourceAuxiliaryUnitMask b e) H Ma Mb Na Nb f ψ)]
      simp only [sourcePrimitiveRectangularPrefixMean, sourcePrimitiveNormalizedMean,
        Finset.mul_sum, mul_assoc]

theorem sourcePrimitiveRectangularPrefixMean_low_high
    (a b : ℤ → ℂ) (H N Q C : ℕ) (Ma Mb : ℤ) (Na Nb : ℕ) :
    sourcePrimitiveRectangularPrefixMean a b H Ma Mb Na Nb (Finset.Icc 2 Q) =
      sourcePrimitiveRectangularPrefixMean a b H Ma Mb Na Nb (lowConductorSet N Q C) +
      sourcePrimitiveRectangularPrefixMean a b H Ma Mb Na Nb (highConductorSet N Q C) := by
  unfold sourcePrimitiveRectangularPrefixMean sourcePrimitiveNormalizedMean
  rw [← Finset.sum_union (lowConductorSet_disjoint_highConductorSet N Q C),
    lowConductorSet_union_highConductorSet]

end GoldbachChowla
