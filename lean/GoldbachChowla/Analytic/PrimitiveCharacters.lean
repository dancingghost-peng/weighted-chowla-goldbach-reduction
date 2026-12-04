import GoldbachChowla.Analytic.CharacterDiscrepancy

/-! Finite primitive-character replacement, adapted from the local
PaperACharacterInduction proof to Mathlib's pinned 4.24 interfaces.
The auxiliary unit mask is retained exactly; no large-sieve or BV
estimate is a premise or conclusion of this module. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

theorem character_eq_changeLevel_primitive {q : ℕ}
    (χ : DirichletCharacter ℂ q) :
    χ = DirichletCharacter.changeLevel χ.conductor_dvd_level χ.primitiveCharacter :=
  χ.factorsThrough_conductor.eq_changeLevel

theorem primitiveCharacter_agrees_on_units {q : ℕ}
    (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : n.Coprime q) :
    χ.primitiveCharacter (n : ZMod χ.conductor) = χ (n : ZMod q) := by
  have h := congrArg
    (fun ψ : DirichletCharacter ℂ q => ψ (ZMod.unitOfCoprime n hn : ZMod q))
    (character_eq_changeLevel_primitive χ)
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd] at h
  simpa only [ZMod.coe_unitOfCoprime, ZMod.cast_natCast χ.conductor_dvd_level] using h.symm

theorem primitiveCharacter_eq_one_iff {q : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) : χ.primitiveCharacter = 1 ↔ χ = 1 := by
  letI : NeZero q := ⟨hq.ne'⟩
  constructor
  · intro hp
    have h := character_eq_changeLevel_primitive χ
    rw [hp, map_one] at h
    exact h
  · intro hχ
    subst χ
    exact DirichletCharacter.primitiveCharacter_one

theorem finiteCharacterSum_primitive_mask (s : Finset ℕ) (f : ℕ → ℂ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    finiteCharacterSum s f χ = finiteCharacterSum s
      (fun n => if n.Coprime q then f n else 0) χ.primitiveCharacter := by
  unfold finiteCharacterSum
  apply Finset.sum_congr rfl
  intro n _
  dsimp only
  by_cases hn : n.Coprime q
  · rw [if_pos hn, primitiveCharacter_agrees_on_units χ hn]
  · rw [if_neg hn, MulChar.map_nonunit χ
      (fun hu => hn ((ZMod.isUnit_iff_coprime n q).mp hu)), mul_zero, zero_mul]

theorem finiteCharacterSum_product (s t : Finset ℕ) (α β : ℕ → ℂ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (∑ z ∈ s ×ˢ t, α z.1 * β z.2 * χ ((z.1*z.2 : ℕ) : ZMod q)) =
      finiteCharacterSum s α χ * finiteCharacterSum t β χ := by
  rw [Finset.sum_product, finiteCharacterSum, finiteCharacterSum, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro n _
  rw [Nat.cast_mul, map_mul]
  ring

theorem finiteCharacterSum_product_primitive_mask
    (s t : Finset ℕ) (α β : ℕ → ℂ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (∑ z ∈ s ×ˢ t, α z.1 * β z.2 * χ ((z.1*z.2 : ℕ) : ZMod q)) =
      finiteCharacterSum s (fun n => if n.Coprime q then α n else 0) χ.primitiveCharacter *
      finiteCharacterSum t (fun n => if n.Coprime q then β n else 0) χ.primitiveCharacter := by
  rw [finiteCharacterSum_product, finiteCharacterSum_primitive_mask s,
    finiteCharacterSum_primitive_mask t]

end GoldbachChowla
