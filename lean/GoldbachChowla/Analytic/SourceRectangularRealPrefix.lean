import GoldbachChowla.Analytic.SourcePrimeProductPrefixDiscrepancy
import GoldbachChowla.Analytic.SourceGlobalGridCenter

/-! The complex product-fiber rectangle and the real source prefix use
exactly the same progression and unit-sample center.  Multiplicities are
retained when the finite fiber is viewed as a real-valued source. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open BombieriVinogradov

namespace GoldbachChowla

theorem sourceRectangularProductFiberCoeff_zero_of_not_mem (a b : ℤ → ℂ)
    (Na U n : ℕ) (hn : n ∉ sourceRectangularProductCarrier 0 0 Na U) :
    sourceRectangularProductFiberCoeff a b 0 0 Na U n = 0 := by
  apply Finset.sum_eq_zero
  intro z hz
  have hne : z.1.toNat * z.2.toNat ≠ n := by
    intro h
    exact hn (Finset.mem_image.mpr ⟨z, hz, h⟩)
  exact ite_eq_right hne

theorem sourceRectangularProductCarrier_pos (Na U n : ℕ)
    (hn : n ∈ sourceRectangularProductCarrier 0 0 Na U) : 0 < n := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hm, hp⟩ := Finset.mem_product.mp hz
  have hm1 := (Finset.mem_Icc.mp hm).1
  have hp1 := (Finset.mem_Icc.mp hp).1
  exact Nat.mul_pos (by omega) (by omega)

theorem sourceRectangularProductFiberCoeff_prefix_sample (a b : ℤ → ℂ)
    (Na U y : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ n ∈ (Finset.Icc 1 y).filter P, sourceRectangularProductFiberCoeff a b 0 0 Na U n) =
      ∑ n ∈ (sourceRectangularProductCarrier 0 0 Na U).filter P,
        sourceRectangularPrefixFiberCoeff a b y 0 0 Na U n := by
  let T := sourceRectangularProductCarrier 0 0 Na U
  have hsub : T.filter (fun n => n ≤ y ∧ P n) ⊆ (Finset.Icc 1 y).filter P := by
    intro n hn
    obtain ⟨hnT, hny, hP⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨sourceRectangularProductCarrier_pos Na U n hnT, hny⟩, hP⟩
  have heq :
      (∑ n ∈ T.filter (fun n => n ≤ y ∧ P n), sourceRectangularProductFiberCoeff a b 0 0 Na U n) =
        ∑ n ∈ (Finset.Icc 1 y).filter P, sourceRectangularProductFiberCoeff a b 0 0 Na U n := by
    apply Finset.sum_subset hsub
    intro n hn hnnot
    apply sourceRectangularProductFiberCoeff_zero_of_not_mem
    intro hnT
    obtain ⟨hny, hP⟩ := Finset.mem_filter.mp hn
    exact hnnot (Finset.mem_filter.mpr ⟨hnT, (Finset.mem_Icc.mp hny).2, hP⟩)
  rw [← heq]
  simp only [Finset.sum_filter, sourceRectangularPrefixFiberCoeff]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hP : P n <;> by_cases hy : n ≤ y <;> simp [hP, hy]

def sourcePrimeRectangleSource {k : ℕ} (I : Fin k → Finset ℕ)
    (P : (Fin k → ℕ) → Prop) (J : Finset ℕ) (Na U : ℕ) : Source :=
  fun N n => (sourceRectangularProductFiberCoeff (sourcePrimeBoxCoeff I P)
    (sourcePrimeIntervalUnitCoeff N 1 J) 0 0 Na U n).re

theorem sourcePrimeRectangleSource_discrepancy_eq_re {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop)
    (J : Finset ℕ) (N Na U q y : ℕ) (hy : y ≤ N) :
    unitSampleSourcePrefixDiscrepancy (sourcePrimeRectangleSource I P J Na U) N q y =
      (sourcePrimeProductPrefixDiscrepancy I P N J y 0 0 Na U q (N % q)).re := by
  have hpred : ∀ n ∈ Finset.Icc 1 y, (q ∣ N - n) ↔ Nat.ModEq q n (N % q) := by
    intro n hn
    have hnN := (Finset.mem_Icc.mp hn).2.trans hy
    simpa only [Nat.ModEq, Nat.mod_mod] using (Nat.modEq_iff_dvd' hnN).symm
  have hfilter : (Finset.Icc 1 y).filter (fun n => q ∣ N - n) =
      (Finset.Icc 1 y).filter (fun n => Nat.ModEq q n (N % q)) :=
    Finset.filter_congr hpred
  unfold unitSampleSourcePrefixDiscrepancy fullSourceProgressionPrefix sourcePrimeRectangleSource
  rw [hfilter]
  unfold sourcePrimeProductPrefixDiscrepancy sourceRectangularPrefixDiscrepancy
    finiteUnitDiscrepancy finiteAPSum finiteUnitSample
  have hAP := sourceRectangularProductFiberCoeff_prefix_sample
    (sourcePrimeBoxCoeff I P) (sourcePrimeIntervalUnitCoeff N 1 J) Na U y
    (fun n => Nat.ModEq q n (N % q))
  have hUnit := sourceRectangularProductFiberCoeff_prefix_sample
    (sourcePrimeBoxCoeff I P) (sourcePrimeIntervalUnitCoeff N 1 J) Na U y
    (fun n => n.Coprime q)
  rw [Complex.sub_re, ← Complex.ofReal_natCast, Complex.div_ofReal_re,
    ← hAP, ← hUnit]
  simp only [Complex.re_sum]

theorem sourcePrimeRectangleSource_prefixMax_le {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop)
    (J : Finset ℕ) (N Na U q : ℕ) (hq : 0 < q) (hcop : q.Coprime N) :
    unitSampleSourcePrefixMaxError (sourcePrimeRectangleSource I P J Na U) N q ≤
      sourcePrimeProductPrefixDiscrepancyMax I P N J N 0 0 Na U q := by
  apply unitSampleSourcePrefixMaxError_le_of_prefix_bound
  intro y hy
  rw [sourcePrimeRectangleSource_discrepancy_eq_re I P J N Na U q y hy]
  exact (Complex.abs_re_le_norm _).trans
    (sourcePrimeProductPrefixDiscrepancy_norm_le_max I P N J N y hy 0 0 Na U q (N % q)
      (Nat.mod_lt N hq) ((ZMod.coprime_mod_iff_coprime N q).mpr hcop.symm))

end GoldbachChowla
