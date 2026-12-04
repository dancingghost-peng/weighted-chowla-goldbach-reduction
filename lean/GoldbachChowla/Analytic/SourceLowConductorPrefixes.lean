import GoldbachChowla.Analytic.SourceBilinearPrefixes
import GoldbachChowla.Analytic.SourceBilinearScalar
import GoldbachChowla.Analytic.SourcePrimeProducts
import GoldbachChowla.Analytic.PrimeCharacterPowerIntervals
import GoldbachChowla.Analytic.SourceBVLogBounds
import ErdosStraus.BombieriVinogradov.Reduction.LowConductor

/-! Low primitive conductors for actual prime-product hyperbolic prefixes.
The prime axis uses the common coarse window `1 .. U`; its actual support
is the interval `Ioc a b`. Endpoint-uniform prime SW controls every prefix
at the actual axis scale U, with no factor for the number of prefixes. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open Filter BombieriVinogradov

namespace GoldbachChowla

theorem sourcePrimePrefix_mem_clip (a b m Y p : ℕ) (hm : 0 < m) :
    p ∈ Finset.Ioc a (max a (min b (Y / m))) ↔
      p ∈ Finset.Ioc a b ∧ m * p ≤ Y := by
  have hdiv : p ≤ Y / m ↔ m * p ≤ Y := by
    rw [Nat.le_div_iff_mul_le hm, Nat.mul_comm p m]
  simp only [Finset.mem_Ioc]
  omega

theorem sourceSum_int_window_eq_nat (U : ℕ) (F : ℤ → ℂ) :
    (∑ n ∈ Finset.Icc (0 + 1 : ℤ) (0 + (U : ℤ)), F n) =
      ∑ p ∈ Finset.Ioc 0 U, F (p : ℤ) := by
  symm
  apply Finset.sum_bij (fun (p : ℕ) _ => (p : ℤ))
  · intro p hp
    simp only [Finset.mem_Ioc] at hp
    simp only [Finset.mem_Icc]
    omega
  · intro p hp r hr hpr
    exact_mod_cast hpr
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    refine ⟨n.toNat, ?_, ?_⟩
    · simp only [Finset.mem_Ioc]
      omega
    · omega
  · intro p hp
    rfl

theorem sourcePrimePrefix_row_eq
    (N e a b U Y : ℕ) (hbU : b ≤ U) (m : ℤ) (hm : 1 ≤ m)
    (q : ℕ) (χ : PrimitiveCharacter q) :
    (∑ n ∈ Finset.Icc (0 + 1 : ℤ) (0 + (U : ℤ)),
      sourcePrimeIntervalUnitCoeff N e (Finset.Ioc a b) n *
        χ.1 ((m * n : ℤ) : ZMod q) * (if m * n ≤ (Y : ℤ) then 1 else 0)) =
      χ.1 (m : ZMod q) * primeCharacterMaskedOn N e
        (Finset.Ioc a (max a (min b (Y / m.toNat)))) χ.1 := by
  have hmnat : 0 < m.toNat := by omega
  have hmcast : (m.toNat : ℤ) = m := by omega
  have hcut (p : ℕ) : m * (p : ℤ) ≤ (Y : ℤ) ↔ m.toNat * p ≤ Y := by
    rw [← hmcast]
    exact_mod_cast (Iff.rfl : m.toNat * p ≤ Y ↔ m.toNat * p ≤ Y)
  rw [sourceSum_int_window_eq_nat]
  have hset :
      ((Finset.Ioc 0 U).filter fun p => p ∈ Finset.Ioc a b ∧ p.Prime ∧
        p.Coprime N ∧ p.Coprime e ∧ m.toNat * p ≤ Y) =
      (((Finset.Ioc a (max a (min b (Y / m.toNat)))).filter Nat.Prime).filter
        fun p => p.Coprime N ∧ p.Coprime e) := by
    ext p
    simp only [Finset.mem_filter, sourcePrimePrefix_mem_clip a b m.toNat Y p hmnat]
    constructor
    · rintro ⟨_, hpI, hp, hpN, hpe, hcut⟩
      exact ⟨⟨⟨hpI, hcut⟩, hp⟩, hpN, hpe⟩
    · rintro ⟨⟨⟨hpI, hcut⟩, hp⟩, hpN, hpe⟩
      have hpI' := Finset.mem_Ioc.mp hpI
      exact ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hpI, hp, hpN, hpe, hcut⟩
  unfold primeCharacterMaskedOn
  rw [← hset, Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [sourcePrimeIntervalUnitCoeff, Int.toNat_natCast, hcut,
    Int.cast_mul, Int.cast_natCast, map_mul]
  split_ifs <;> simp_all

theorem sourcePrimePrefix_norm_le
    (c : ℤ → ℂ) (A K : ℝ) (hA : 0 ≤ A) (_hK : 0 ≤ K)
    (N e a b U Y : ℕ) (hab : a ≤ b) (hbU : b ≤ U)
    (Ma : ℤ) (Na : ℕ)
    (hm : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), 1 ≤ m)
    (hc : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), ‖c m‖ ≤ A)
    (q : ℕ) (χ : PrimitiveCharacter q)
    (hprime : ∀ v w : ℕ, v ≤ w → w ≤ U →
      ‖primeCharacterMaskedOn N e (Finset.Ioc v w) χ.1‖ ≤ K) :
    ‖rectangularSharpHyperbolicCharacterSum (sourceAuxiliaryUnitMask c e)
        (sourcePrimeIntervalUnitCoeff N e (Finset.Ioc a b)) Y Ma 0 Na U q χ‖ ≤
      A * (Na : ℝ) * K := by
  have hrow (m : ℤ) (hmI : m ∈ Finset.Icc (Ma + 1) (Ma + Na)) :
      ‖∑ n ∈ Finset.Icc (0 + 1 : ℤ) (0 + (U : ℤ)),
        sourceAuxiliaryUnitMask c e m *
          sourcePrimeIntervalUnitCoeff N e (Finset.Ioc a b) n *
          χ.1 ((m * n : ℤ) : ZMod q) * (if m * n ≤ (Y : ℤ) then 1 else 0)‖ ≤
        A * K := by
    have hfactor : (∑ n ∈ Finset.Icc (0 + 1 : ℤ) (0 + (U : ℤ)),
        sourceAuxiliaryUnitMask c e m *
          sourcePrimeIntervalUnitCoeff N e (Finset.Ioc a b) n *
          χ.1 ((m * n : ℤ) : ZMod q) * (if m * n ≤ (Y : ℤ) then 1 else 0)) =
        sourceAuxiliaryUnitMask c e m *
          (∑ n ∈ Finset.Icc (0 + 1 : ℤ) (0 + (U : ℤ)),
            sourcePrimeIntervalUnitCoeff N e (Finset.Ioc a b) n *
              χ.1 ((m * n : ℤ) : ZMod q) * (if m * n ≤ (Y : ℤ) then 1 else 0)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      ring
    rw [hfactor, sourcePrimePrefix_row_eq N e a b U Y hbU m (hm m hmI) q χ,
      norm_mul, norm_mul]
    have hmask : ‖sourceAuxiliaryUnitMask c e m‖ ≤ A := by
      unfold sourceAuxiliaryUnitMask
      split_ifs
      · exact hc m hmI
      · simpa using hA
    have hclip : max a (min b (Y / m.toNat)) ≤ U := max_le (hab.trans hbU)
      ((min_le_left _ _).trans hbU)
    have hp := hprime a (max a (min b (Y / m.toNat))) (le_max_left _ _) hclip
    have hχ := DirichletCharacter.norm_le_one χ.1 (m : ZMod q)
    calc
      _ ≤ A * (1 * K) := mul_le_mul hmask (mul_le_mul hχ hp (norm_nonneg _)
        (by norm_num)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hA
      _ = A * K := by ring
  unfold rectangularSharpHyperbolicCharacterSum
  calc
    _ ≤ ∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na),
        ‖∑ n ∈ Finset.Icc (0 + 1 : ℤ) (0 + (U : ℤ)),
          sourceAuxiliaryUnitMask c e m *
            sourcePrimeIntervalUnitCoeff N e (Finset.Ioc a b) n *
            χ.1 ((m * n : ℤ) : ZMod q) * (if m * n ≤ (Y : ℤ) then 1 else 0)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.Icc (Ma + 1) (Ma + Na), A * K := Finset.sum_le_sum hrow
    _ = A * (Na : ℝ) * K := by
      rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
      have heq : Ma + (Na : ℤ) + 1 - (Ma + 1) = (Na : ℤ) := by ring
      rw [heq, Int.toNat_natCast]
      ring

theorem sourcePrimePrefixMax_le
    (c : ℤ → ℂ) (A K : ℝ) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (N e a b U T : ℕ) (hab : a ≤ b) (hbU : b ≤ U)
    (Ma : ℤ) (Na : ℕ)
    (hm : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), 1 ≤ m)
    (hc : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), ‖c m‖ ≤ A)
    (q : ℕ) (χ : PrimitiveCharacter q)
    (hprime : ∀ v w : ℕ, v ≤ w → w ≤ U →
      ‖primeCharacterMaskedOn N e (Finset.Ioc v w) χ.1‖ ≤ K) :
    rectangularSharpHyperbolicPrefixMaxAmplitudeUpTo (sourceAuxiliaryUnitMask c e)
        (sourcePrimeIntervalUnitCoeff N e (Finset.Ioc a b)) T Ma 0 Na U q χ ≤
      A * (Na : ℝ) * K := by
  obtain ⟨Y, _, hY⟩ := exists_rectangularSharpHyperbolicPrefixMaxAmplitudeUpTo_eq
    (sourceAuxiliaryUnitMask c e) (sourcePrimeIntervalUnitCoeff N e (Finset.Ioc a b))
    T Ma 0 Na U q χ
  rw [hY]
  exact sourcePrimePrefix_norm_le c A K hA hK N e a b U Y hab hbU Ma Na hm hc q χ hprime

theorem sourcePrimitiveNormalizedMean_le_card
    (F : (q : ℕ) → PrimitiveCharacter q → ℝ) (S : Finset ℕ)
    (K : ℝ) (hK : 0 ≤ K) (hS : ∀ q ∈ S, 0 < q)
    (hF : ∀ q ∈ S, ∀ χ, F q χ ≤ K) :
    sourcePrimitiveNormalizedMean F S ≤ (S.card : ℝ) * K := by
  unfold sourcePrimitiveNormalizedMean
  calc
    _ ≤ ∑ _q ∈ S, K := by
      apply Finset.sum_le_sum
      intro q hq
      have hφ : (0 : ℝ) < q.totient := by
        exact_mod_cast Nat.totient_pos.mpr (hS q hq)
      have hcard : (Fintype.card (PrimitiveCharacter q) : ℝ) ≤ q.totient := by
        exact_mod_cast primitiveCharacter_card_le_totient_basic q (hS q hq)
      calc
        _ ≤ (1 / (q.totient : ℝ)) *
            ((Fintype.card (PrimitiveCharacter q) : ℝ) * K) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
            (Finset.sum_le_sum (s := (Finset.univ : Finset (PrimitiveCharacter q)))
              (fun χ _ => hF q hq χ))
        _ ≤ (1 / (q.totient : ℝ)) * ((q.totient : ℝ) * K) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hK) (by positivity)
        _ = K := by field_simp
    _ = (S.card : ℝ) * K := by simp

theorem sourceLowConductorSet_card_le (N Q D : ℕ) :
    (lowConductorSet N Q D).card ≤ logConductorThreshold N D := by
  calc
    _ ≤ (Finset.Icc 1 (logConductorThreshold N D)).card := by
      apply Finset.card_le_card
      intro q hq
      obtain ⟨hqI, hqR⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hqI).1; omega, hqR⟩
    _ = _ := by simp

theorem sourcePrimeProductPrefixMean_low_le {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop)
    (N e Q D a b U T : ℕ) (hab : a ≤ b) (hbU : b ≤ U)
    (Ma : ℤ) (Na : ℕ)
    (hm : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), 1 ≤ m)
    (K : ℝ) (hK : 0 ≤ K)
    (hprime : ∀ q ∈ lowConductorSet N Q D, ∀ χ : PrimitiveCharacter q,
      ∀ v w : ℕ, v ≤ w → w ≤ U →
        ‖primeCharacterMaskedOn N e (Finset.Ioc v w) χ.1‖ ≤ K) :
    sourcePrimitiveRectangularPrefixMean (sourceAuxiliaryUnitMask (sourcePrimeBoxCoeff I P) e)
        (sourcePrimeIntervalUnitCoeff N e (Finset.Ioc a b)) T Ma 0 Na U
        (lowConductorSet N Q D) ≤
      (logConductorThreshold N D : ℝ) * (k.factorial : ℝ) * (Na : ℝ) * K := by
  have hbound : 0 ≤ (k.factorial : ℝ) * (Na : ℝ) * K := by positivity
  have hmmean := sourcePrimitiveNormalizedMean_le_card
    (fun q χ => rectangularSharpHyperbolicPrefixMaxAmplitudeUpTo
      (sourceAuxiliaryUnitMask (sourcePrimeBoxCoeff I P) e)
      (sourcePrimeIntervalUnitCoeff N e (Finset.Ioc a b)) T Ma 0 Na U q χ)
    (lowConductorSet N Q D) ((k.factorial : ℝ) * (Na : ℝ) * K) hbound
    (by intro q hq; have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1; omega)
    (by
      intro q hq χ
      exact sourcePrimePrefixMax_le (sourcePrimeBoxCoeff I P) (k.factorial : ℝ) K
        (Nat.cast_nonneg _) hK N e a b U T hab hbU Ma Na hm
        (fun m _ => sourcePrimeBoxCoeff_norm_le I P m) q χ (hprime q hq χ))
  change sourcePrimitiveRectangularPrefixMean _ _ T Ma 0 Na U _ ≤ _ at hmmean
  refine hmmean.trans ?_
  have hcard : ((lowConductorSet N Q D).card : ℝ) ≤ logConductorThreshold N D := by
    exact_mod_cast sourceLowConductorSet_card_le N Q D
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcard hbound

def sourceLowCofactorPrimeProductPrefixMean {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop)
    (N Q D : ℕ) (J : Finset ℕ) (T : ℕ) (Ma : ℤ) (Na U : ℕ) : ℝ :=
  ∑ e ∈ Finset.Icc 1 Q, (1 / (e.totient : ℝ)) *
    sourcePrimitiveRectangularPrefixMean (sourceAuxiliaryUnitMask (sourcePrimeBoxCoeff I P) e)
      (sourcePrimeIntervalUnitCoeff N e J) T Ma 0 Na U (lowConductorSet N (Q / e) D)

theorem sourceLowCofactorPrimeProductPrefixMean_le {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop)
    (N Q D a b U T : ℕ) (hab : a ≤ b) (hbU : b ≤ U)
    (Ma : ℤ) (Na : ℕ)
    (hm : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), 1 ≤ m)
    (K : ℝ) (hK : 0 ≤ K)
    (hprime : ∀ e ∈ Finset.Icc 1 Q, ∀ q ∈ lowConductorSet N (Q / e) D,
      ∀ χ : PrimitiveCharacter q, ∀ v w : ℕ, v ≤ w → w ≤ U →
        ‖primeCharacterMaskedOn N e (Finset.Ioc v w) χ.1‖ ≤ K) :
    sourceLowCofactorPrimeProductPrefixMean I P N Q D (Finset.Ioc a b) T Ma Na U ≤
      conductorHarmonicFactor Q ^ 2 *
        ((logConductorThreshold N D : ℝ) * (k.factorial : ℝ) * (Na : ℝ) * K) := by
  let B : ℝ := (logConductorThreshold N D : ℝ) * (k.factorial : ℝ) * (Na : ℝ) * K
  have hB : 0 ≤ B := by dsimp [B]; positivity
  unfold sourceLowCofactorPrimeProductPrefixMean
  calc
    _ ≤ ∑ e ∈ Finset.Icc 1 Q, (1 / (e.totient : ℝ)) * B := by
      apply Finset.sum_le_sum
      intro e he
      exact mul_le_mul_of_nonneg_left
        (sourcePrimeProductPrefixMean_low_le I P N e (Q / e) D a b U T hab hbU Ma Na
          hm K hK (hprime e he)) (by positivity)
    _ = (∑ e ∈ Finset.Icc 1 Q, (1 / (e.totient : ℝ))) * B := by rw [Finset.sum_mul]
    _ ≤ conductorHarmonicFactor Q ^ 2 * B := by
      apply mul_le_mul_of_nonneg_right _ hB
      simpa only [one_div] using sum_inv_totient_le_harmonic_sq Q

theorem sourceLowCofactorPrimeProductPrefixMean_eq_auxiliary {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop)
    (N Q D : ℕ) (J : Finset ℕ) (T : ℕ) (Ma : ℤ) (Na U : ℕ) :
    sourceLowCofactorPrimeProductPrefixMean I P N Q D J T Ma Na U =
      ∑ e ∈ Finset.Icc 1 Q, (1 / (e.totient : ℝ)) *
        sourcePrimitiveRectangularPrefixMean (sourceAuxiliaryUnitMask (sourcePrimeBoxCoeff I P) e)
          (sourceAuxiliaryUnitMask (sourcePrimeIntervalUnitCoeff N 1 J) e)
          T Ma 0 Na U (lowConductorSet N (Q / e) D) := by
  simp only [sourceLowCofactorPrimeProductPrefixMean, sourceAuxiliaryUnitMask_primeInterval]

/-- Genuine endpoint-uniform SW, specialized to the actual grouped prime
coefficients, then summed over primitive conductors and auxiliary cofactors.
The constant is uniform in all finite boxes and all prefix maxima. -/
theorem sourceLowCofactorPrimeProductPrefixMean_precision
    (sigma : ℝ) (D H : ℕ) (hsigma : 0 < sigma) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ U Q a b T : ℕ, ∀ Ma : ℤ, ∀ Na : ℕ,
      Q ≤ N → (N : ℝ)^sigma ≤ (U : ℝ) → a ≤ b → b ≤ U →
      (∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), 1 ≤ m) →
      ∀ (k : ℕ) (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop),
        sourceLowCofactorPrimeProductPrefixMean I P N Q D (Finset.Ioc a b) T Ma Na U ≤
          4 * (k.factorial : ℝ) * C * ((Na : ℝ) * (U : ℝ)) *
            (Real.log N)^(D + 2) / (Real.log N)^H := by
  obtain ⟨C, hC, hSW⟩ := primeCharacter_masked_power_interval_precision
    sigma (D : ℝ) (H : ℝ) hsigma (by exact_mod_cast hH)
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨C, hC, ?_⟩
  filter_upwards [hSW, hlog.eventually_ge_atTop 1] with N hsw hL
  intro U Q a b T Ma Na hQN hNU hab hbU hm k I P
  have hLp : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hL
  have hR : (logConductorThreshold N D : ℝ) ≤ (Real.log N)^D := by
    unfold logConductorThreshold
    exact Nat.floor_le (pow_nonneg hLp.le D)
  have hcofactor := sourceLowCofactorPrimeProductPrefixMean_le I P N Q D a b U T hab hbU
    Ma Na hm (C * U / (Real.log N)^H) (by positivity) (by
      intro e he q hq χ v w hvw hwU
      have hepos : 0 < e := by have := (Finset.mem_Icc.mp he).1; omega
      have heN : e ≤ N := (Finset.mem_Icc.mp he).2.trans hQN
      have hq2 : 2 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      have hqR : (q : ℝ) ≤ logConductorThreshold N D := by
        exact_mod_cast (Finset.mem_filter.mp hq).2
      have hqlog : (q : ℝ) ≤ (Real.log N)^(D : ℝ) := by
        simpa only [Real.rpow_natCast] using hqR.trans hR
      have hp := hsw U q e hNU (by omega) hqlog hepos heN v w hvw hwU χ.1
        (primitiveCharacter_ne_one_of_two_le hq2 χ)
      simpa only [Real.rpow_natCast] using hp)
  have hHarm : conductorHarmonicFactor Q ^ 2 ≤ (2 * Real.log N)^2 :=
    pow_le_pow_left₀ (conductorHarmonicFactor_nonneg Q)
      (sourceBV_harmonic_le_log N Q hQN hL) 2
  refine hcofactor.trans ?_
  calc
    _ ≤ (2 * Real.log N)^2 *
        ((Real.log N)^D * (k.factorial : ℝ) * (Na : ℝ) *
          (C * U / (Real.log N)^H)) := by
      apply mul_le_mul hHarm _ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)) (by positivity)
    _ = _ := by rw [pow_add]; ring

end GoldbachChowla
