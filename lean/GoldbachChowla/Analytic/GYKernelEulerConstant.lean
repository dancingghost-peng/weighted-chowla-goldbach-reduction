import GoldbachChowla.Analytic.WheelNormalization
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic

/-! Identification of the genuine prime product with the existing
singular series, including the factor at two and the finite corrections. -/

set_option autoImplicit false
noncomputable section
open Set
open scoped BigOperators Classical

namespace GoldbachChowla

private def gyBaseEulerFactor (p : Nat.Primes) : ℝ :=
  if 2 < p.val then oddEulerFactor p.val else 1

private def gyFiniteEulerCorrection (N p : ℕ) : ℝ :=
  if p = 2 then 2 else if p ∣ N then singularCorrection p else 1

private theorem gyBaseEulerFactor_hasProd :
    HasProd gyBaseEulerFactor primeEulerProduct := by
  let e : OddPrimeIndex → Nat.Primes := fun p => ⟨p.val, p.property.1⟩
  have he : Function.Injective e := by
    intro p q hpq
    exact Subtype.ext (congrArg (fun x : Nat.Primes => x.val) hpq)
  have hout : ∀ p : Nat.Primes, p ∉ range e → gyBaseEulerFactor p = 1 := by
    intro p hp
    by_cases hodd : 2 < p.val
    · exact False.elim (hp ⟨⟨p.val, p.property, hodd⟩, Subtype.ext rfl⟩)
    · simp [gyBaseEulerFactor, hodd]
  apply (he.hasProd_iff hout).mp
  apply HasProd.congr_fun primeEulerFactor_multipliable.hasProd
  intro p
  change gyBaseEulerFactor (e p) = primeEulerFactor p
  simp [e, gyBaseEulerFactor, p.property.2,
    oddEulerFactor, primeEulerFactor, primeEulerDefect]

private theorem gyFiniteEulerCorrection_hasProd (N : ℕ) (hN : N ≠ 0) (heven : Even N) :
    HasProd (fun p : Nat.Primes => gyFiniteEulerCorrection N p.val)
      (2 * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), singularCorrection p) := by
  let S : Finset Nat.Primes := N.primeFactors.subtype Nat.Prime
  have hprod : HasProd (fun p : Nat.Primes => gyFiniteEulerCorrection N p.val)
      (∏ p ∈ S, gyFiniteEulerCorrection N p.val) := by
    apply hasProd_prod_of_ne_finset_one
    intro p hp
    have hnot : ¬p.val ∣ N := by
      intro hdiv
      apply hp
      exact Finset.mem_subtype.mpr (Nat.mem_primeFactors.mpr ⟨p.property, hdiv, hN⟩)
    have htwo : p.val ≠ 2 := by
      intro hh
      exact hnot (hh ▸ heven.two_dvd)
    simp [gyFiniteEulerCorrection, htwo, hnot]
  have hvalue : (∏ p ∈ S, gyFiniteEulerCorrection N p.val) =
      2 * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), singularCorrection p := by
    change (∏ p ∈ N.primeFactors.subtype Nat.Prime,
      gyFiniteEulerCorrection N p.val) = _
    rw [Finset.prod_subtype_of_mem (gyFiniteEulerCorrection N)
      (fun p hp => (Nat.mem_primeFactors.mp hp).1)]
    have hset : N.primeFactors = insert 2 (N.primeFactors.filter (fun p => 2 < p)) := by
      ext p
      simp only [Finset.mem_insert, Finset.mem_filter]
      constructor
      · intro hp
        by_cases htwo : p = 2
        · exact Or.inl htwo
        · exact Or.inr ⟨hp, by have hh := (Nat.mem_primeFactors.mp hp).1.two_le; omega⟩
      · rintro (rfl | ⟨hp, _⟩)
        · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven.two_dvd, hN⟩
        · exact hp
    conv_lhs => rw [hset, Finset.prod_insert (by simp)]
    simp only [gyFiniteEulerCorrection, ite_true]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    have hodd := (Finset.mem_filter.mp hp).2
    have hdiv := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).2.1
    simp [show p ≠ 2 by omega, hdiv]
  simpa only [hvalue] using hprod

theorem wheelPrimeFactor_hasProd_singularSeries (N : ℕ) (hN : N ≠ 0) (heven : Even N) :
    HasProd (fun p : Nat.Primes => wheelPrimeFactor N p.val) (singularSeries N) := by
  have hprod := gyBaseEulerFactor_hasProd.mul (gyFiniteEulerCorrection_hasProd N hN heven)
  have hvalue : primeEulerProduct *
      (2 * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), singularCorrection p) =
        singularSeries N := by
    change primeEulerProduct *
      (2 * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), singularCorrection p) =
        2 * primeEulerProduct *
          (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), singularCorrection p)
    ring
  rw [hvalue] at hprod
  apply HasProd.congr_fun hprod
  intro p
  change wheelPrimeFactor N p.val = gyBaseEulerFactor p * gyFiniteEulerCorrection N p.val
  by_cases htwo : p.val = 2
  · norm_num [gyBaseEulerFactor, gyFiniteEulerCorrection, wheelPrimeFactor, htwo, heven.two_dvd]
  · have hodd : 2 < p.val := by have hh := p.property.two_le; omega
    rw [gyBaseEulerFactor, if_pos hodd, gyFiniteEulerCorrection, if_neg htwo]
    exact wheelPrimeFactor_odd N p.val hodd

end GoldbachChowla
