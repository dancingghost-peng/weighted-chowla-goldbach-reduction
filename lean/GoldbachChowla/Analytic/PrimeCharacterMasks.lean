import GoldbachChowla.Analytic.PrimeCharacterSmallModuli
import GoldbachChowla.Analytic.PrimeFactorCardBound

/-! Removing target and auxiliary unit masks from a prime-character block
costs only the number of distinct prime factors of the two moduli. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

def primeCharacterOn (I : Finset ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ p ∈ I.filter Nat.Prime, χ (p : ZMod q)

def primeCharacterMaskedOn (N e : ℕ) (I : Finset ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ p ∈ (I.filter Nat.Prime).filter (fun p => p.Coprime N ∧ p.Coprime e), χ (p : ZMod q)

theorem primeCharacterOn_mask_split (N e : ℕ) (I : Finset ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) :
    primeCharacterOn I χ = primeCharacterMaskedOn N e I χ+
      ∑ p ∈ (I.filter Nat.Prime).filter (fun p => ¬ (p.Coprime N ∧ p.Coprime e)),
        χ (p : ZMod q) := by
  exact (Finset.sum_filter_add_sum_filter_not (I.filter Nat.Prime)
    (fun p => p.Coprime N ∧ p.Coprime e) (fun p => χ (p : ZMod q))).symm

theorem primeCharacterOn_mask_error (N e : ℕ) (hN : N ≠ 0) (he : e ≠ 0)
    (I : Finset ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterMaskedOn N e I χ-primeCharacterOn I χ‖ ≤
      (N.primeFactors.card : ℝ)+(e.primeFactors.card : ℝ) := by
  let B := (I.filter Nat.Prime).filter (fun p => ¬ (p.Coprime N ∧ p.Coprime e))
  have hB : B ⊆ N.primeFactors ∪ e.primeFactors := by
    intro p hp
    obtain ⟨hpI,hmask⟩ := Finset.mem_filter.mp hp
    have hprime := (Finset.mem_filter.mp hpI).2
    by_cases hpN : p.Coprime N
    · have hpe : ¬ p.Coprime e := fun hpe => hmask ⟨hpN,hpe⟩
      exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr
        ⟨hprime,hprime.dvd_iff_not_coprime.mpr hpe,he⟩)
    · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr
        ⟨hprime,hprime.dvd_iff_not_coprime.mpr hpN,hN⟩)
  have hcard : (B.card : ℝ) ≤ (N.primeFactors.card : ℝ)+(e.primeFactors.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hB).trans (Finset.card_union_le _ _)
  have hsum : ‖∑ p ∈ B, χ (p : ZMod q)‖ ≤ (B.card : ℝ) := by
    calc
      _ ≤ ∑ p ∈ B, ‖χ (p : ZMod q)‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ B, (1 : ℝ) := Finset.sum_le_sum (fun p _ => DirichletCharacter.norm_le_one χ _)
      _ = _ := by simp
  have hsplit := primeCharacterOn_mask_split N e I χ
  change primeCharacterOn I χ = primeCharacterMaskedOn N e I χ+∑ p ∈ B, χ (p : ZMod q) at hsplit
  rw [hsplit]
  have heq : primeCharacterMaskedOn N e I χ-
      (primeCharacterMaskedOn N e I χ+∑ p ∈ B, χ (p : ZMod q)) =
      -(∑ p ∈ B, χ (p : ZMod q)) := by ring
  rw [heq,norm_neg]
  exact hsum.trans hcard

theorem primeCharacterMaskedOn_norm_le (N e : ℕ) (hN : N ≠ 0) (he : e ≠ 0)
    (I : Finset ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterMaskedOn N e I χ‖ ≤ ‖primeCharacterOn I χ‖+
      (Real.log N+Real.log e)/Real.log 2 := by
  have htriangle : ‖primeCharacterMaskedOn N e I χ‖ ≤
      ‖primeCharacterOn I χ‖+‖primeCharacterMaskedOn N e I χ-primeCharacterOn I χ‖ := by
    calc
      _ = ‖primeCharacterOn I χ+(primeCharacterMaskedOn N e I χ-primeCharacterOn I χ)‖ := by
        congr 1
        ring
      _ ≤ _ := norm_add_le _ _
  have hcard := add_le_add (primeFactors_card_le_log hN) (primeFactors_card_le_log he)
  rw [← add_div] at hcard
  exact htriangle.trans (add_le_add le_rfl
    ((primeCharacterOn_mask_error N e hN he I χ).trans hcard))

theorem primeCharacterMaskedOn_norm_le_tau (N e : ℕ) (hN : N ≠ 0) (he : e ≠ 0)
    (I : Finset ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterMaskedOn N e I χ‖ ≤ ‖primeCharacterOn I χ‖+
      Real.log N/Real.log 2+(e.divisors.card : ℝ) := by
  have hecard : (e.primeFactors.card : ℝ) ≤ (e.divisors.card : ℝ) := by
    exact_mod_cast primeFactors_card_le_divisors_card e
  have htriangle : ‖primeCharacterMaskedOn N e I χ‖ ≤
      ‖primeCharacterOn I χ‖+‖primeCharacterMaskedOn N e I χ-primeCharacterOn I χ‖ := by
    calc
      _ = ‖primeCharacterOn I χ+(primeCharacterMaskedOn N e I χ-primeCharacterOn I χ)‖ := by
        congr 1
        ring
      _ ≤ _ := norm_add_le _ _
  have herr := (primeCharacterOn_mask_error N e hN he I χ).trans
    (add_le_add (primeFactors_card_le_log hN) hecard)
  exact (htriangle.trans (add_le_add le_rfl herr)).trans_eq (by ring)

end GoldbachChowla
