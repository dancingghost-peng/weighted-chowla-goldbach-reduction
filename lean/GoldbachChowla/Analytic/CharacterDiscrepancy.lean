import GoldbachChowla.Source.IntegerWeight
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Exact finite character decomposition with the same source's unit-class
sample as center. This is finite algebra and a triangle inequality; no
Bombieri--Vinogradov or large-sieve estimate is asserted. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

def finiteAPSum (s : Finset ℕ) (f : ℕ → ℂ) (q a : ℕ) : ℂ :=
  ∑ n ∈ s.filter (fun n => Nat.ModEq q n a), f n

/-- The principal-character sample of the same finite source, retaining
the auxiliary coprimality mask. -/
def finiteUnitSample (s : Finset ℕ) (f : ℕ → ℂ) (q : ℕ) : ℂ :=
  ∑ n ∈ s.filter (fun n => n.Coprime q), f n

def finiteCharacterSum (s : Finset ℕ) (f : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) : ℂ := ∑ n ∈ s, f n * χ (n : ZMod q)

def finiteUnitDiscrepancy (s : Finset ℕ) (f : ℕ → ℂ) (q a : ℕ) : ℂ :=
  finiteAPSum s f q a - finiteUnitSample s f q / (q.totient : ℂ)

theorem finiteCharacterSum_principal (s : Finset ℕ) (f : ℕ → ℂ) (q : ℕ) :
    finiteCharacterSum s f (1 : DirichletCharacter ℂ q) = finiteUnitSample s f q := by
  simp only [finiteCharacterSum, finiteUnitSample, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hc : n.Coprime q
  · have hu := (ZMod.isUnit_iff_coprime n q).mpr hc
    rw [MulChar.one_apply hu, if_pos hc, mul_one]
  · have hu : ¬ IsUnit (n : ZMod q) := by
      simpa only [ZMod.isUnit_iff_coprime] using hc
    rw [MulChar.map_nonunit _ hu, if_neg hc, mul_zero]

/-- Orthogonality for a genuinely finite source, before removing the
principal character. The center has not been changed to a global mass. -/
theorem finiteAPSum_scaled_eq_characters (s : Finset ℕ) (f : ℕ → ℂ)
    (q : ℕ) (hq : 0 < q) (a : ℕ) (ha : a.Coprime q) :
    (q.totient : ℂ) * finiteAPSum s f q a =
      ∑ χ : DirichletCharacter ℂ q,
        χ ((a : ZMod q)⁻¹) * finiteCharacterSum s f χ := by
  letI : NeZero q := ⟨hq.ne'⟩
  have hau : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have horth (n : ℕ) := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hau (n : ZMod q)
  calc
    _ = ∑ n ∈ s, f n * (∑ χ : DirichletCharacter ℂ q,
          χ ((a : ZMod q)⁻¹) * χ (n : ZMod q)) := by
      simp only [finiteAPSum, Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [← Finset.mul_sum, horth n]
      by_cases hna : (n : ZMod q) = (a : ZMod q)
      · have hmod := (ZMod.natCast_eq_natCast_iff n a q).mp hna
        simp [hmod, hna.symm, mul_comm]
      · have hmod : ¬ Nat.ModEq q n a := by
          simpa only [← ZMod.natCast_eq_natCast_iff] using hna
        simp [hmod, hna, Ne.symm hna]
    _ = ∑ χ : DirichletCharacter ℂ q,
          χ ((a : ZMod q)⁻¹) * finiteCharacterSum s f χ := by
      simp only [finiteCharacterSum, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro χ _
      apply Finset.sum_congr rfl
      intro n _
      ring

/-- Exact nonprincipal-character expansion. The subtracted term is
precisely the same source's unit sample divided by `φ(q)`. -/
theorem finiteUnitDiscrepancy_eq_nonprincipal (s : Finset ℕ) (f : ℕ → ℂ)
    (q : ℕ) (hq : 0 < q) (a : ℕ) (ha : a.Coprime q) :
    finiteUnitDiscrepancy s f q a =
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
        χ ((a : ZMod q)⁻¹) * finiteCharacterSum s f χ) / (q.totient : ℂ) := by
  letI : NeZero q := ⟨hq.ne'⟩
  have hau : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hphi : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  have hainv : IsUnit ((a : ZMod q)⁻¹) := by
    obtain ⟨u, hu⟩ := hau
    rw [← hu, ZMod.inv_coe_unit]
    exact (u⁻¹).isUnit
  have hprincipal : (1 : DirichletCharacter ℂ q) ((a : ZMod q)⁻¹) *
      finiteCharacterSum s f (1 : DirichletCharacter ℂ q) = finiteUnitSample s f q := by
    rw [MulChar.one_apply hainv, finiteCharacterSum_principal, one_mul]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (DirichletCharacter ℂ q))
    (fun χ => χ ((a : ZMod q)⁻¹) * finiteCharacterSum s f χ) (Finset.mem_univ 1)
  rw [hprincipal] at hsplit
  have hprogress : finiteAPSum s f q a =
      (∑ χ : DirichletCharacter ℂ q,
        χ ((a : ZMod q)⁻¹) * finiteCharacterSum s f χ)/(q.totient : ℂ) := by
    apply (eq_div_iff hphi).mpr
    simpa only [mul_comm] using finiteAPSum_scaled_eq_characters s f q hq a ha
  rw [finiteUnitDiscrepancy, hprogress, ← sub_div, ← hsplit]
  ring

/-- The finite triangle estimate needed before any distribution theorem.
Only nonprincipal character sums remain, with the exact unit center. -/
theorem norm_finiteUnitDiscrepancy_le (s : Finset ℕ) (f : ℕ → ℂ)
    (q : ℕ) (hq : 0 < q) (a : ℕ) (ha : a.Coprime q) :
    ‖finiteUnitDiscrepancy s f q a‖ ≤
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
        ‖finiteCharacterSum s f χ‖)/(q.totient : ℝ) := by
  rw [finiteUnitDiscrepancy_eq_nonprincipal s f q hq a ha, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
        ‖χ ((a : ZMod q)⁻¹) * finiteCharacterSum s f χ‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro χ _
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)

/-- A concrete finite prefix of the actual source, with no replacement of
its auxiliary unit sample by a global mass. -/
theorem actualSource_prefix_discrepancy_eq_nonprincipal (s : Shell) (N y q a : ℕ)
    (hq : 0 < q) (ha : a.Coprime q) :
    finiteUnitDiscrepancy (Finset.Icc 1 y) (fun n => (actualSource s N n : ℂ)) q a =
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
        χ ((a : ZMod q)⁻¹) *
          finiteCharacterSum (Finset.Icc 1 y) (fun n => (actualSource s N n : ℂ)) χ) /
        (q.totient : ℂ) :=
  finiteUnitDiscrepancy_eq_nonprincipal _ _ q hq a ha

theorem actualSource_prefix_discrepancy_norm_le (s : Shell) (N y q a : ℕ)
    (hq : 0 < q) (ha : a.Coprime q) :
    ‖finiteUnitDiscrepancy (Finset.Icc 1 y) (fun n => (actualSource s N n : ℂ)) q a‖ ≤
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
        ‖finiteCharacterSum (Finset.Icc 1 y) (fun n => (actualSource s N n : ℂ)) χ‖) /
        (q.totient : ℝ) :=
  norm_finiteUnitDiscrepancy_le _ _ q hq a ha

end GoldbachChowla
