import GoldbachChowla.Analytic.PrimeSmallModuli

/-! Nonprincipal prime-character sums in logarithmic conductor ranges.
The finite residue expansion and the cancellation of the common
logarithmic-integral center are exact. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace GoldbachChowla

def primeCharacterPrefix (y : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ p ∈ (Finset.range (y+1)).filter Nat.Prime, χ (p : ZMod q)

theorem primeCharacterPrefix_eq_residue_sum (y q : ℕ) (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) :
    primeCharacterPrefix y χ = ∑ a ∈ Finset.range q,
      (BombieriVinogradov.primesInAP y q a : ℂ) * χ (a : ZMod q) := by
  let P := (Finset.range (y+1)).filter Nat.Prime
  have hmap : ∀ p ∈ P, p%q ∈ Finset.range q :=
    fun p _ => Finset.mem_range.mpr (Nat.mod_lt p hq)
  have hh := Finset.sum_fiberwise_of_maps_to hmap (fun p => χ (p : ZMod q))
  rw [primeCharacterPrefix,← hh]
  apply Finset.sum_congr rfl
  intro a ha
  have haq : a < q := Finset.mem_range.mp ha
  have hset : P.filter (fun p => p%q = a) =
      (Finset.range (y+1)).filter (fun p => p.Prime ∧ p ≡ a [MOD q]) := by
    ext p
    simp only [P,Finset.mem_filter,Nat.ModEq,Nat.mod_eq_of_lt haq,and_assoc]
  have hterm : (∑ p ∈ P.filter (fun p => p%q = a), χ (p : ZMod q)) =
      ∑ _p ∈ P.filter (fun p => p%q = a), χ (a : ZMod q) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hmod : p ≡ a [MOD q] := by
      change p%q = a%q
      rw [Nat.mod_eq_of_lt haq]
      exact (Finset.mem_filter.mp hp).2
    exact congrArg χ ((ZMod.natCast_eq_natCast_iff p a q).mpr hmod)
  rw [hterm,Finset.sum_const,nsmul_eq_mul,hset]
  rfl

theorem nonprincipal_sum_reduced_residue_values (q : ℕ) (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    (∑ a ∈ Finset.range q, χ (a : ZMod q)) = 0 := by
  letI : NeZero q := ⟨hq.ne'⟩
  rw [← BombieriVinogradov.sum_zmod_eq_sum_range]
  exact MulChar.sum_eq_zero_of_ne_one hχ

theorem primeCharacterPrefix_eq_centered_residue_sum (y q : ℕ) (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    primeCharacterPrefix y χ = ∑ a ∈ Finset.range q,
      (BombieriVinogradov.primeAPError y q a : ℂ) * χ (a : ZMod q) := by
  rw [primeCharacterPrefix_eq_residue_sum y q hq χ]
  simp only [BombieriVinogradov.primeAPError,Complex.ofReal_sub,sub_mul,
    Finset.sum_sub_distrib,← Finset.mul_sum,nonprincipal_sum_reduced_residue_values q hq χ hχ,
    mul_zero,sub_zero,Complex.ofReal_natCast]

theorem primeCharacterPrefix_norm_le_of_primeAPError (N y q : ℕ) (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (E : ℝ) (hE : 0 ≤ E)
    (herr : ∀ a ∈ BombieriVinogradov.unitResidues q,
      |BombieriVinogradov.primeAPError y q a| ≤ E) :
    ‖primeCharacterPrefix y χ‖ ≤ q*E := by
  rw [primeCharacterPrefix_eq_centered_residue_sum y q hq χ hχ]
  calc
    _ ≤ ∑ a ∈ Finset.range q,
        ‖(BombieriVinogradov.primeAPError y q a : ℂ)*χ (a : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ Finset.range q, E := by
      apply Finset.sum_le_sum
      intro a ha
      by_cases hcop : a.Coprime q
      · have hau : a ∈ BombieriVinogradov.unitResidues q := Finset.mem_filter.mpr ⟨ha,hcop⟩
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) (DirichletCharacter.norm_le_one χ _)).trans
          (herr a hau)
      · have hnon : ¬ IsUnit (a : ZMod q) := fun h => hcop ((ZMod.isUnit_iff_coprime a q).mp h)
        simpa only [MulChar.map_nonunit χ hnon,mul_zero,norm_zero] using hE
    _ = q*E := by simp

theorem primeCharacterSmallModuli_prefix_precision (D H : ℝ) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ (Real.log N)^D → ∀ y : ℕ, y ≤ N →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖primeCharacterPrefix y χ‖ ≤ C*N/(Real.log N)^H := by
  let M := max D 0
  have hM : 0 ≤ M := le_max_right D 0
  obtain ⟨C,hC,hprime⟩ := primeSmallModuli_prefix_precision D (H+M) (by linarith)
  refine ⟨C,hC,?_⟩
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hprime,hlog.eventually_ge_atTop 1] with N hprimeN hL
  intro q hqpos hq y hy χ hχ
  have hLpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hL
  have hE : 0 ≤ C*N/(Real.log N)^(H+M) := by positivity
  have hbound := primeCharacterPrefix_norm_le_of_primeAPError N y q hqpos χ hχ
    (C*N/(Real.log N)^(H+M)) hE (hprimeN q hqpos hq y hy)
  have hqM : (q : ℝ) ≤ (Real.log N)^M := hq.trans
    (Real.rpow_le_rpow_of_exponent_le hL (le_max_left D 0))
  calc
    _ ≤ q*(C*N/(Real.log N)^(H+M)) := hbound
    _ ≤ (Real.log N)^M*(C*N/(Real.log N)^(H+M)) := mul_le_mul_of_nonneg_right hqM hE
    _ = C*N/(Real.log N)^H := by
      rw [Real.rpow_add hLpos]
      field_simp

end GoldbachChowla
