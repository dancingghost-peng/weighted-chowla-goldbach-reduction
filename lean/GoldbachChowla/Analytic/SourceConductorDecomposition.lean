import GoldbachChowla.Analytic.PrimitiveCharacters
import ErdosStraus.BombieriVinogradov.Reduction.Primitive

/-! Exact conductor regrouping for arbitrary finite rectangular sources.
The cofactor unit mask survives the passage to a primitive character.
No distribution or cancellation estimate is a hypothesis. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open BombieriVinogradov

namespace GoldbachChowla

theorem finiteCharacterSum_primitive_cofactor_mask (s : Finset ℕ) (a : ℕ → ℂ)
    {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) :
    finiteCharacterSum s a χ = finiteCharacterSum s
      (fun n => if n.Coprime (q/χ.conductor) then a n else 0) χ.primitiveCharacter := by
  rw [finiteCharacterSum_primitive_mask]
  unfold finiteCharacterSum
  apply Finset.sum_congr rfl
  intro n _
  dsimp only
  have hprod : χ.conductor*(q/χ.conductor) = q := Nat.mul_div_cancel' χ.conductor_dvd_level
  have hcop : n.Coprime q ↔ n.Coprime χ.conductor ∧ n.Coprime (q/χ.conductor) := by
    calc
      _ ↔ n.Coprime (χ.conductor*(q/χ.conductor)) := by rw [hprod]
      _ ↔ _ := Nat.coprime_mul_iff_right
  by_cases hnf : n.Coprime χ.conductor
  · by_cases hne : n.Coprime (q/χ.conductor)
    · rw [if_pos ((hcop).mpr ⟨hnf,hne⟩),if_pos hne]
    · rw [if_neg (fun h => hne ((hcop).mp h).2),if_neg hne]
  · have hnon : ¬ IsUnit (n : ZMod χ.conductor) :=
      fun h => hnf ((ZMod.isUnit_iff_coprime n χ.conductor).mp h)
    rw [MulChar.map_nonunit χ.primitiveCharacter hnon]
    simp only [mul_zero]

def sourcePrimitiveCofactorBlock (s t : Finset ℕ) (a b : ℕ → ℂ)
    (e d : ℕ) (ψ : PrimitiveCharacter d) : ℝ :=
  ‖finiteCharacterSum s (fun n => if n.Coprime e then a n else 0) ψ.val‖ *
    ‖finiteCharacterSum t (fun n => if n.Coprime e then b n else 0) ψ.val‖

theorem sourcePrimitiveCofactorBlock_nonneg (s t : Finset ℕ) (a b : ℕ → ℂ)
    (e d : ℕ) (ψ : PrimitiveCharacter d) :
    0 ≤ sourcePrimitiveCofactorBlock s t a b e d ψ :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem sourceRectangularCharacters_eq_conductor_sum (s t : Finset ℕ) (a b : ℕ → ℂ)
    (q : ℕ) (hq : 0 < q) :
    (∑ χ ∈ nonprincipalCharacters q,
      ‖finiteCharacterSum s a χ‖*‖finiteCharacterSum t b χ‖) =
      ∑ d ∈ nonprincipalConductors q, ∑ ψ : PrimitiveCharacter d,
        sourcePrimitiveCofactorBlock s t a b (q/d) d ψ := by
  calc
    _ = ∑ χ ∈ nonprincipalCharacters q,
        sourcePrimitiveCofactorBlock s t a b (q/χ.conductor) χ.conductor
          (conductorPrimitiveCharacter χ) := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [finiteCharacterSum_primitive_cofactor_mask s a hq χ,
        finiteCharacterSum_primitive_cofactor_mask t b hq χ]
      rfl
    _ = _ := sum_nonprincipal_by_conductor hq
      (fun d ψ => sourcePrimitiveCofactorBlock s t a b (q/d) d ψ)

theorem sourceRectangularCharacters_normalized_le_cofactors
    (s t : Finset ℕ) (a b : ℕ → ℂ) (q : ℕ) (hq : 0 < q) :
    ((q.totient : ℝ)⁻¹)*
      (∑ χ ∈ nonprincipalCharacters q,
        ‖finiteCharacterSum s a χ‖*‖finiteCharacterSum t b χ‖) ≤
      ∑ d ∈ nonprincipalConductors q,
        ((d.totient : ℝ)⁻¹)*(((q/d).totient : ℝ)⁻¹)*
          ∑ ψ : PrimitiveCharacter d, sourcePrimitiveCofactorBlock s t a b (q/d) d ψ := by
  rw [sourceRectangularCharacters_eq_conductor_sum s t a b q hq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  obtain ⟨hddiv,hd2⟩ := Finset.mem_filter.mp hd
  have hdq : d ∣ q := Nat.dvd_of_mem_divisors hddiv
  have hdpos : 0 < d := by omega
  have hepos : 0 < q/d := Nat.div_pos (Nat.le_of_dvd hq hdq) hdpos
  have hw := multiple_inv_totient_le_product d (q/d) hdpos hepos
  rw [Nat.mul_div_cancel' hdq] at hw
  exact mul_le_mul_of_nonneg_right hw
    (Finset.sum_nonneg (fun ψ _ => sourcePrimitiveCofactorBlock_nonneg s t a b (q/d) d ψ))

end GoldbachChowla
