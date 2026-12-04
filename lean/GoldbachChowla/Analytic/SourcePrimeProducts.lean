import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Nat.Factors
import Mathlib.Data.List.Permutation
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Uniform multiplicity and energy bounds for grouped prime axes.

Unique prime factorization bounds every fiber of a product of `k` primes
by `k!`, including repeated primes.  Arbitrary finite boxes and additional
restrictions only reduce the fiber.  No divisor-moment estimate is needed.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

theorem sourcePrimeLists_card_le_factorial
    (S : Finset (List ℕ)) (n k : ℕ)
    (hlength : ∀ L ∈ S, L.length ≤ k)
    (hprime : ∀ L ∈ S, ∀ p ∈ L, p.Prime)
    (hprod : ∀ L ∈ S, L.prod = n) : S.card ≤ k.factorial := by
  by_cases hS : S.Nonempty
  · obtain ⟨L, hL⟩ := hS
    have hperm := Nat.primeFactorsList_unique (hprod L hL) (hprime L hL)
    have hnlength : n.primeFactorsList.length ≤ k := by
      rw [← hperm.length_eq]
      exact hlength L hL
    have hsub : S ⊆ n.primeFactorsList.permutations.toFinset := by
      intro U hU
      apply List.mem_toFinset.mpr
      exact List.mem_permutations.mpr
        (Nat.primeFactorsList_unique (hprod U hU) (hprime U hU))
    calc
      S.card ≤ n.primeFactorsList.permutations.toFinset.card := Finset.card_le_card hsub
      _ ≤ n.primeFactorsList.permutations.length := List.toFinset_card_le _
      _ = n.primeFactorsList.length.factorial := List.length_permutations _
      _ ≤ k.factorial := Nat.factorial_le hnlength
  · simp only [Finset.not_nonempty_iff_eq_empty] at hS
    simp [hS]

theorem sourcePrimeTuples_card_le_factorial
    (k n : ℕ) (S : Finset (Fin k → ℕ))
    (hprime : ∀ x ∈ S, ∀ i, (x i).Prime)
    (hprod : ∀ x ∈ S, (∏ i, x i) = n) : S.card ≤ k.factorial := by
  rw [← Finset.card_image_of_injective S List.ofFn_injective]
  apply sourcePrimeLists_card_le_factorial (S.image List.ofFn) n k
  · intro L hL
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hL
    simp
  · intro L hL p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact hprime x hx i
  · intro L hL
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hL
    simpa only [List.prod_ofFn] using hprod x hx

def sourcePrimeBoxFiber {k : ℕ} (I : Fin k → Finset ℕ)
    (P : (Fin k → ℕ) → Prop) (n : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset I).filter (fun x =>
    (∀ i, (x i).Prime) ∧ P x ∧ (∏ i, x i) = n)

theorem sourcePrimeBoxFiber_card_le_factorial {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop) (n : ℕ) :
    (sourcePrimeBoxFiber I P n).card ≤ k.factorial := by
  apply sourcePrimeTuples_card_le_factorial k n
  · intro x hx
    exact (Finset.mem_filter.mp hx).2.1
  · intro x hx
    exact (Finset.mem_filter.mp hx).2.2.2

def sourcePrimeBoxCoeff {k : ℕ} (I : Fin k → Finset ℕ)
    (P : (Fin k → ℕ) → Prop) (n : ℤ) : ℂ :=
  ((sourcePrimeBoxFiber I P n.toNat).card : ℂ)

theorem sourcePrimeBoxCoeff_norm_le {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop) (n : ℤ) :
    ‖sourcePrimeBoxCoeff I P n‖ ≤ (k.factorial : ℝ) := by
  rw [sourcePrimeBoxCoeff, Complex.norm_natCast]
  exact_mod_cast sourcePrimeBoxFiber_card_le_factorial I P n.toNat

theorem sourcePrimeBoxCoeff_energy_le {k : ℕ}
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop) (M : ℤ) (T : ℕ) :
    (∑ n ∈ Finset.Icc (M + 1) (M + T), ‖sourcePrimeBoxCoeff I P n‖ ^ 2) ≤
      (k.factorial : ℝ) ^ 2 * (T : ℝ) := by
  calc
    _ ≤ ∑ _n ∈ Finset.Icc (M + 1) (M + T), (k.factorial : ℝ) ^ 2 := by
      exact Finset.sum_le_sum fun n _ =>
        pow_le_pow_left₀ (norm_nonneg _) (sourcePrimeBoxCoeff_norm_le I P n) 2
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.Icc (M + 1) (M + T)).card = T := by
        rw [Int.card_Icc]
        have h : M + (T : ℤ) + 1 - (M + 1) = (T : ℤ) := by ring
        rw [h, Int.toNat_natCast]
      rw [hcard]
      ring

theorem sourcePrimeBoxCoeff_energy_le_sixteen {k : ℕ} (hk : k ≤ 16)
    (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop) (M : ℤ) (T : ℕ) :
    (∑ n ∈ Finset.Icc (M + 1) (M + T), ‖sourcePrimeBoxCoeff I P n‖ ^ 2) ≤
      ((16 : ℕ).factorial : ℝ) ^ 2 * (T : ℝ) := by
  refine (sourcePrimeBoxCoeff_energy_le I P M T).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  exact_mod_cast Nat.factorial_le hk

end GoldbachChowla
