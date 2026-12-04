import GoldbachChowla.Analytic.SourcePrefixCharacterTransport

/-! Literal product-fiber discrepancies for finite rectangular sources.
Each product coefficient is the sum of all factor-pair coefficients, so
collisions preserve multiplicity.  Both the prefix and unit-class center
are taken from that same finite pushforward source. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open BombieriVinogradov

namespace GoldbachChowla

def sourceRectangularPairCarrier (Ma Mb : ℤ) (Na Nb : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (Ma + 1) (Ma + Na) ×ˢ Finset.Icc (Mb + 1) (Mb + Nb)

def sourceRectangularProductCarrier (Ma Mb : ℤ) (Na Nb : ℕ) : Finset ℕ :=
  (sourceRectangularPairCarrier Ma Mb Na Nb).image (fun z => z.1.toNat * z.2.toNat)

def sourceRectangularProductFiberCoeff (a b : ℤ → ℂ) (Ma Mb : ℤ) (Na Nb k : ℕ) : ℂ :=
  ∑ z ∈ sourceRectangularPairCarrier Ma Mb Na Nb,
    if z.1.toNat * z.2.toNat = k then a z.1 * b z.2 else 0

def sourceRectangularPrefixFiberCoeff (a b : ℤ → ℂ) (Y : ℕ)
    (Ma Mb : ℤ) (Na Nb k : ℕ) : ℂ :=
  if k ≤ Y then sourceRectangularProductFiberCoeff a b Ma Mb Na Nb k else 0

theorem sourceRectangularProductFiberCoeff_transform (a b : ℤ → ℂ)
    (Ma Mb : ℤ) (Na Nb : ℕ) (F : ℕ → ℂ) :
    (∑ k ∈ sourceRectangularProductCarrier Ma Mb Na Nb,
      sourceRectangularProductFiberCoeff a b Ma Mb Na Nb k * F k) =
      ∑ z ∈ sourceRectangularPairCarrier Ma Mb Na Nb,
        a z.1 * b z.2 * F (z.1.toNat * z.2.toNat) := by
  unfold sourceRectangularProductFiberCoeff
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  have hmem : z.1.toNat * z.2.toNat ∈ sourceRectangularProductCarrier Ma Mb Na Nb :=
    Finset.mem_image.mpr ⟨z, hz, rfl⟩
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_eq_single (z.1.toNat * z.2.toNat)]
  · simp
  · intro k hk hne
    exact if_neg (Ne.symm hne)
  · exact fun h => (h hmem).elim

theorem sourceRectangularPrefixFiberSample_eq (a b : ℤ → ℂ) (Y : ℕ)
    (Ma Mb : ℤ) (Na Nb : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ k ∈ (sourceRectangularProductCarrier Ma Mb Na Nb).filter P,
      sourceRectangularPrefixFiberCoeff a b Y Ma Mb Na Nb k) =
      ∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na),
        ∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb),
          if m.toNat * n.toNat ≤ Y ∧ P (m.toNat * n.toNat) then a m * b n else 0 := by
  calc
    _ = ∑ k ∈ sourceRectangularProductCarrier Ma Mb Na Nb,
        sourceRectangularProductFiberCoeff a b Ma Mb Na Nb k *
          (if k ≤ Y ∧ P k then 1 else 0) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hY : k ≤ Y <;> by_cases hP : P k <;>
        simp [sourceRectangularPrefixFiberCoeff, hY, hP]
    _ = _ := by
      rw [sourceRectangularProductFiberCoeff_transform]
      simp only [sourceRectangularPairCarrier, Finset.sum_product, mul_ite, mul_one, mul_zero]

theorem sourceRectangularPrefixFiber_characterSum (a b : ℤ → ℂ) (Y : ℕ)
    (Ma Mb : ℤ) (Na Nb : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    finiteCharacterSum (sourceRectangularProductCarrier Ma Mb Na Nb)
      (sourceRectangularPrefixFiberCoeff a b Y Ma Mb Na Nb) χ =
      sourceRectangularPrefixCharacterSum a b Y Ma Mb Na Nb χ := by
  calc
    _ = ∑ k ∈ sourceRectangularProductCarrier Ma Mb Na Nb,
        sourceRectangularProductFiberCoeff a b Ma Mb Na Nb k *
          (χ (k : ZMod q) * (if k ≤ Y then 1 else 0)) := by
      unfold finiteCharacterSum
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hY : k ≤ Y <;> simp [sourceRectangularPrefixFiberCoeff, hY]
    _ = _ := by
      rw [sourceRectangularProductFiberCoeff_transform]
      simp only [sourceRectangularPairCarrier, Finset.sum_product,
        sourceRectangularPrefixCharacterSum, mul_assoc]

def sourceRectangularPrefixDiscrepancy (a b : ℤ → ℂ) (Y : ℕ)
    (Ma Mb : ℤ) (Na Nb q c : ℕ) : ℂ :=
  finiteUnitDiscrepancy (sourceRectangularProductCarrier Ma Mb Na Nb)
    (sourceRectangularPrefixFiberCoeff a b Y Ma Mb Na Nb) q c

theorem sourceRectangularPrefixDiscrepancy_eq_pair_sums (a b : ℤ → ℂ) (Y : ℕ)
    (Ma Mb : ℤ) (Na Nb q c : ℕ) :
    sourceRectangularPrefixDiscrepancy a b Y Ma Mb Na Nb q c =
      (∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na),
        ∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb),
          if m.toNat * n.toNat ≤ Y ∧ Nat.ModEq q (m.toNat * n.toNat) c
          then a m * b n else 0) -
      (∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na),
        ∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb),
          if m.toNat * n.toNat ≤ Y ∧ (m.toNat * n.toNat).Coprime q
          then a m * b n else 0) / (q.totient : ℂ) := by
  unfold sourceRectangularPrefixDiscrepancy finiteUnitDiscrepancy finiteAPSum finiteUnitSample
  apply congrArg₂ (fun x y : ℂ => x - y / (q.totient : ℂ))
  · simpa only [Finset.sum_filter] using
      sourceRectangularPrefixFiberSample_eq a b Y Ma Mb Na Nb (fun k => Nat.ModEq q k c)
  · simpa only [Finset.sum_filter] using
      sourceRectangularPrefixFiberSample_eq a b Y Ma Mb Na Nb (fun k => k.Coprime q)

theorem sourceRectangularPrefixDiscrepancy_eq_nonprincipal (a b : ℤ → ℂ) (Y : ℕ)
    (Ma Mb : ℤ) (Na Nb q c : ℕ) (hq : 0 < q) (hc : c.Coprime q) :
    sourceRectangularPrefixDiscrepancy a b Y Ma Mb Na Nb q c =
      (∑ χ ∈ nonprincipalCharacters q,
        χ ((c : ZMod q)⁻¹) *
          sourceRectangularPrefixCharacterSum a b Y Ma Mb Na Nb χ) / (q.totient : ℂ) := by
  rw [sourceRectangularPrefixDiscrepancy, finiteUnitDiscrepancy_eq_nonprincipal _ _ q hq c hc]
  simp only [nonprincipalCharacters, sourceRectangularPrefixFiber_characterSum]

theorem sourceRectangularPrefixDiscrepancy_norm_le_characters (a b : ℤ → ℂ) (H Y : ℕ)
    (hY : Y ≤ H) (Ma Mb : ℤ) (Na Nb q c : ℕ) (hq : 0 < q) (hc : c.Coprime q) :
    ‖sourceRectangularPrefixDiscrepancy a b Y Ma Mb Na Nb q c‖ ≤
      (1 / (q.totient : ℝ)) * ∑ χ ∈ nonprincipalCharacters q,
        sourceRectangularPrefixCharacterMax a b H Ma Mb Na Nb χ := by
  have h := norm_finiteUnitDiscrepancy_le
    (sourceRectangularProductCarrier Ma Mb Na Nb)
    (sourceRectangularPrefixFiberCoeff a b Y Ma Mb Na Nb) q hq c hc
  change ‖sourceRectangularPrefixDiscrepancy a b Y Ma Mb Na Nb q c‖ ≤ _ at h
  simp only [sourceRectangularPrefixFiber_characterSum] at h
  calc
    _ ≤ (∑ χ ∈ nonprincipalCharacters q,
        ‖sourceRectangularPrefixCharacterSum a b Y Ma Mb Na Nb χ‖) / (q.totient : ℝ) := h
    _ ≤ (∑ χ ∈ nonprincipalCharacters q,
        sourceRectangularPrefixCharacterMax a b H Ma Mb Na Nb χ) / (q.totient : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum fun χ hχ =>
        sourceRectangularPrefixCharacterSum_norm_le_max a b H Y hY Ma Mb Na Nb χ
    _ = _ := by ring

def sourceRectangularPrefixDiscrepancyValues (a b : ℤ → ℂ) (H : ℕ)
    (Ma Mb : ℤ) (Na Nb q : ℕ) : Finset ℝ :=
  insert 0 (((Finset.range (H + 1) ×ˢ Finset.range q).filter
    (fun z => z.2.Coprime q)).image
      (fun z => ‖sourceRectangularPrefixDiscrepancy a b z.1 Ma Mb Na Nb q z.2‖))

def sourceRectangularPrefixDiscrepancyMax (a b : ℤ → ℂ) (H : ℕ)
    (Ma Mb : ℤ) (Na Nb q : ℕ) : ℝ :=
  (sourceRectangularPrefixDiscrepancyValues a b H Ma Mb Na Nb q).max' (by
    unfold sourceRectangularPrefixDiscrepancyValues
    exact Finset.insert_nonempty _ _)

theorem sourceRectangularPrefixDiscrepancyMax_nonneg (a b : ℤ → ℂ) (H : ℕ)
    (Ma Mb : ℤ) (Na Nb q : ℕ) :
    0 ≤ sourceRectangularPrefixDiscrepancyMax a b H Ma Mb Na Nb q := by
  apply Finset.le_max'
  exact Finset.mem_insert_self _ _

theorem sourceRectangularPrefixDiscrepancy_norm_le_max (a b : ℤ → ℂ) (H Y : ℕ)
    (hY : Y ≤ H) (Ma Mb : ℤ) (Na Nb q c : ℕ) (hcq : c < q) (hc : c.Coprime q) :
    ‖sourceRectangularPrefixDiscrepancy a b Y Ma Mb Na Nb q c‖ ≤
      sourceRectangularPrefixDiscrepancyMax a b H Ma Mb Na Nb q := by
  apply Finset.le_max'
  apply Finset.mem_insert_of_mem
  apply Finset.mem_image.mpr
  refine ⟨(Y, c), Finset.mem_filter.mpr ⟨?_, hc⟩, rfl⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr hcq⟩

theorem sourceRectangularPrefixDiscrepancyMax_le_characters (a b : ℤ → ℂ) (H : ℕ)
    (Ma Mb : ℤ) (Na Nb q : ℕ) (hq : 0 < q) :
    sourceRectangularPrefixDiscrepancyMax a b H Ma Mb Na Nb q ≤
      (1 / (q.totient : ℝ)) * ∑ χ ∈ nonprincipalCharacters q,
        sourceRectangularPrefixCharacterMax a b H Ma Mb Na Nb χ := by
  apply Finset.max'_le
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun χ hχ =>
      sourceRectangularPrefixCharacterMax_nonneg a b H Ma Mb Na Nb χ))
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hzrange, hzunit⟩ := Finset.mem_filter.mp hz
    have hY : z.1 ≤ H := by
      have := Finset.mem_range.mp (Finset.mem_product.mp hzrange).1
      omega
    exact sourceRectangularPrefixDiscrepancy_norm_le_characters
      a b H z.1 hY Ma Mb Na Nb q z.2 hq hzunit

/-- Actual finite maximal product-prefix discrepancy is reduced to
primitive masked maximal hyperbola means with the literal `Q/e` range. -/
theorem sourceRectangularPrefixDiscrepancyMax_sum_le_cofactors
    (a b : ℤ → ℂ) (H Q : ℕ) (Ma Mb : ℤ) (Na Nb : ℕ)
    (hm : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), 0 ≤ m)
    (hn : ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), 0 ≤ n) :
    (∑ q ∈ Finset.Icc 1 Q, sourceRectangularPrefixDiscrepancyMax a b H Ma Mb Na Nb q) ≤
      ∑ e ∈ Finset.Icc 1 Q, (1 / (e.totient : ℝ)) *
        sourcePrimitiveRectangularPrefixMean (sourceAuxiliaryUnitMask a e)
          (sourceAuxiliaryUnitMask b e) H Ma Mb Na Nb (Finset.Icc 2 (Q / e)) := by
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, (1 / (q.totient : ℝ)) *
        ∑ χ ∈ nonprincipalCharacters q,
          sourceRectangularPrefixCharacterMax a b H Ma Mb Na Nb χ := by
      apply Finset.sum_le_sum
      intro q hq
      exact sourceRectangularPrefixDiscrepancyMax_le_characters
        a b H Ma Mb Na Nb q (Finset.mem_Icc.mp hq).1
    _ ≤ _ := sourceRectangularPrefixCharacters_sum_le_cofactors a b H Q Ma Mb Na Nb hm hn

theorem sourceRectangularPrefixDiscrepancyMax_sum_le_low_high
    (a b : ℤ → ℂ) (H N Q C : ℕ) (Ma Mb : ℤ) (Na Nb : ℕ)
    (hm : ∀ m ∈ Finset.Icc (Ma + 1) (Ma + Na), 0 ≤ m)
    (hn : ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), 0 ≤ n) :
    (∑ q ∈ Finset.Icc 1 Q, sourceRectangularPrefixDiscrepancyMax a b H Ma Mb Na Nb q) ≤
      (∑ e ∈ Finset.Icc 1 Q, (1 / (e.totient : ℝ)) *
        sourcePrimitiveRectangularPrefixMean (sourceAuxiliaryUnitMask a e)
          (sourceAuxiliaryUnitMask b e) H Ma Mb Na Nb (lowConductorSet N (Q / e) C)) +
      (∑ e ∈ Finset.Icc 1 Q, (1 / (e.totient : ℝ)) *
        sourcePrimitiveRectangularPrefixMean (sourceAuxiliaryUnitMask a e)
          (sourceAuxiliaryUnitMask b e) H Ma Mb Na Nb (highConductorSet N (Q / e) C)) := by
  have h := sourceRectangularPrefixDiscrepancyMax_sum_le_cofactors a b H Q Ma Mb Na Nb hm hn
  simp_rw [sourcePrimitiveRectangularPrefixMean_low_high _ _ H N _ C,
    mul_add] at h
  rwa [Finset.sum_add_distrib] at h

end GoldbachChowla
