import GoldbachChowla.Analytic.SourceRectangularRealPrefix
import GoldbachChowla.Analytic.SourcePrimeProductBands

/-! Exact tuple multiplicities of the literal masked prime rectangle.
The grouped predicate depends only on the grouped coordinates.  Every
restriction involving the last prime remains on the full tuple side. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

def sourcePrimeRectangleFreeTuples {k : ℕ} (I : Fin k → Finset ℕ)
    (P : (Fin k → ℕ) → Prop) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset I).filter (fun x => (∀ i, (x i).Prime) ∧ P x)

theorem sourcePrimeBoxCoeff_weighted_sum {k : ℕ} (I : Fin k → Finset ℕ)
    (P : (Fin k → ℕ) → Prop) (Na : ℕ)
    (hprod : ∀ x ∈ sourcePrimeRectangleFreeTuples I P, (∏ i, x i) ≤ Na)
    (F : ℕ → ℂ) :
    (∑ m ∈ Finset.Icc (1 : ℤ) Na, sourcePrimeBoxCoeff I P m * F m.toNat) =
      ∑ x ∈ sourcePrimeRectangleFreeTuples I P, F (∏ i, x i) := by
  let X := sourcePrimeRectangleFreeTuples I P
  have hfiber (m : ℤ) : sourcePrimeBoxFiber I P m.toNat =
      X.filter (fun x => (∏ i, x i) = m.toNat) := by
    ext x
    simp only [sourcePrimeBoxFiber, X, sourcePrimeRectangleFreeTuples, Finset.mem_filter]
    tauto
  have hrow (m : ℤ) : sourcePrimeBoxCoeff I P m * F m.toNat =
      ∑ x ∈ X, if (∏ i, x i) = m.toNat then F m.toNat else 0 := by
    rw [sourcePrimeBoxCoeff, hfiber, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  have hp : ∀ i, (x i).Prime := (Finset.mem_filter.mp hx).2.1
  have hpos : 0 < ∏ i, x i := sourcePrimeTuple_product_pos x hp
  have hbound := hprod x hx
  have hm : ((∏ i, x i : ℕ) : ℤ) ∈ Finset.Icc (1 : ℤ) Na := by
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hpos, by exact_mod_cast hbound⟩
  rw [Finset.sum_eq_single ((∏ i, x i : ℕ) : ℤ)]
  · simp only [Int.toNat_natCast, ite_true]
  · intro m hm' hne
    have hnonneg : 0 ≤ m := by have := (Finset.mem_Icc.mp hm').1; omega
    have hn : (∏ i, x i) ≠ m.toNat := by
      intro heq
      have heq' := congrArg (fun n : ℕ => (n : ℤ)) heq
      rw [Int.toNat_of_nonneg hnonneg] at heq'
      exact hne heq'.symm
    exact ite_eq_right hn
  · exact fun hnot => (hnot hm).elim

theorem source_sum_int_Icc_toNat {α : Type*} [AddCommMonoid α]
    (U : ℕ) (F : ℕ → α) :
    (∑ z ∈ Finset.Icc (1 : ℤ) U, F z.toNat) = ∑ p ∈ Finset.Icc 1 U, F p := by
  apply Finset.sum_bij (fun z _ => z.toNat)
  · intro z hz
    have hi := Finset.mem_Icc.mp hz
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro z hz w hw heq
    have hz0 : 0 ≤ z := by have := (Finset.mem_Icc.mp hz).1; omega
    have hw0 : 0 ≤ w := by have := (Finset.mem_Icc.mp hw).1; omega
    have h := congrArg (fun n : ℕ => (n : ℤ)) heq
    simpa only [Int.toNat_of_nonneg hz0, Int.toNat_of_nonneg hw0] using h
  · intro p hp
    refine ⟨(p : ℤ), ?_, by simp⟩
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (Finset.mem_Icc.mp hp).1,
      by exact_mod_cast (Finset.mem_Icc.mp hp).2⟩
  · intro z hz
    rfl

theorem sourcePrimeIntervalUnitCoeff_weighted_sum (N U : ℕ) (J : Finset ℕ)
    (hJ : J ⊆ Finset.Icc 1 U) (F : ℕ → ℂ) :
    (∑ z ∈ Finset.Icc (1 : ℤ) U, sourcePrimeIntervalUnitCoeff N 1 J z * F z.toNat) =
      ∑ p ∈ J, if p.Prime ∧ p.Coprime N then F p else 0 := by
  have hrow (z : ℤ) : sourcePrimeIntervalUnitCoeff N 1 J z * F z.toNat =
      if z.toNat ∈ J ∧ z.toNat.Prime ∧ z.toNat.Coprime N then F z.toNat else 0 := by
    have h1 : z.toNat.Coprime 1 := by simp [Nat.Coprime]
    have hc : (z.toNat ∈ J ∧ z.toNat.Prime ∧ z.toNat.Coprime N ∧ z.toNat.Coprime 1) ↔
        (z.toNat ∈ J ∧ z.toNat.Prime ∧ z.toNat.Coprime N) := by tauto
    unfold sourcePrimeIntervalUnitCoeff
    by_cases h : z.toNat ∈ J ∧ z.toNat.Prime ∧ z.toNat.Coprime N
    · rw [ite_eq_left (hc.mpr h), ite_eq_left h, one_mul]
    · rw [ite_eq_right (fun hh => h (hc.mp hh)), ite_eq_right h, zero_mul]
  simp_rw [hrow]
  rw [source_sum_int_Icc_toNat U
    (fun p => if p ∈ J ∧ p.Prime ∧ p.Coprime N then F p else 0)]
  symm
  calc
    _ = ∑ p ∈ J, if p ∈ J ∧ p.Prime ∧ p.Coprime N then F p else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      simp only [hp, true_and]
    _ = _ := by
      apply Finset.sum_subset hJ
      intro p hp hpnot
      simp only [hpnot, false_and, ite_false]

set_option maxHeartbeats 1000000 in
theorem sourcePrimeRectangleSource_eq_tuple_sum {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop)
    (N Na U n : ℕ) (J : Finset ℕ) (hJ : J ⊆ Finset.Icc 1 U)
    (hprod : ∀ x ∈ sourcePrimeRectangleFreeTuples I P, (∏ i, x i) ≤ Na) :
    sourcePrimeRectangleSource I P J Na U N n =
      ∑ x ∈ sourcePrimeRectangleFreeTuples I P, ∑ p ∈ J,
        if p.Prime ∧ p.Coprime N ∧ (∏ i, x i)*p = n then (1 : ℝ) else 0 := by
  have hcomplex :
      sourceRectangularProductFiberCoeff (sourcePrimeBoxCoeff I P)
          (sourcePrimeIntervalUnitCoeff N 1 J) 0 0 Na U n =
        ∑ x ∈ sourcePrimeRectangleFreeTuples I P, ∑ p ∈ J,
          if p.Prime ∧ p.Coprime N ∧ (∏ i, x i)*p = n then (1 : ℂ) else 0 := by
    unfold sourceRectangularProductFiberCoeff sourceRectangularPairCarrier
    simp only [zero_add, Finset.sum_product]
    calc
      _ = ∑ m ∈ Finset.Icc (1 : ℤ) Na, sourcePrimeBoxCoeff I P m *
          (∑ p ∈ Finset.Icc (1 : ℤ) U,
            sourcePrimeIntervalUnitCoeff N 1 J p *
              (if m.toNat*p.toNat = n then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        split_ifs <;> simp
      _ = ∑ x ∈ sourcePrimeRectangleFreeTuples I P,
          ∑ p ∈ Finset.Icc (1 : ℤ) U,
            sourcePrimeIntervalUnitCoeff N 1 J p *
              (if (∏ i, x i)*p.toNat = n then 1 else 0) :=
        sourcePrimeBoxCoeff_weighted_sum I P Na hprod
          (fun m : ℕ => ∑ p ∈ Finset.Icc (1 : ℤ) U,
            sourcePrimeIntervalUnitCoeff N 1 J p * (if m*p.toNat = n then 1 else 0))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [sourcePrimeIntervalUnitCoeff_weighted_sum N U J hJ
          (fun p : ℕ => if (∏ i, x i)*p = n then 1 else 0)]
        apply Finset.sum_congr rfl
        intro p hp
        by_cases hP : p.Prime ∧ p.Coprime N <;>
          by_cases hn : (∏ i, x i)*p = n <;> simp [hP, hn]
  unfold sourcePrimeRectangleSource
  rw [hcomplex]
  simp only [Complex.re_sum, apply_ite Complex.re, Complex.one_re, Complex.zero_re]

end GoldbachChowla
