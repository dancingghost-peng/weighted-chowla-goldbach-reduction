import GoldbachChowla.Analytic.TotientSquareTail
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-! A finite harmonic lower bound for the unrestricted one-root Selberg
denominator. Every positive integer is injected into a square times a
squarefree cofactor, and the square factor costs at most two. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.TypeIIDefects

theorem oneRoot_squarefree_harmonic_majorization (R : ℕ) :
    (∑ n ∈ Finset.Icc 1 R, (1 : ℝ)/n) ≤
      (∑ k ∈ Finset.Icc 1 R, (1 : ℝ)/(k : ℝ)^2) *
        (∑ d ∈ (Finset.Icc 1 R).filter Squarefree, (1 : ℝ)/d) := by
  have hex : ∀ n : ℕ, ∃ z : ℕ × ℕ, n = z.1^2*z.2 ∧
      (n ≠ 0 → 0 < z.1 ∧ 0 < z.2 ∧ Squarefree z.2) := by
    intro n
    by_cases hn : n = 0
    · exact ⟨(0, 1), by simp [hn]⟩
    · obtain ⟨d, k, hd, hk, hrep, hsf⟩ := Nat.sq_mul_squarefree_of_pos (Nat.pos_of_ne_zero hn)
      exact ⟨(k, d), hrep.symm, fun _ => ⟨hk, hd, hsf⟩⟩
  choose f hf using hex
  let D := (Finset.Icc 1 R).filter Squarefree
  let S := (Finset.Icc 1 R) ×ˢ D
  have hpos (n : ℕ) (hn : n ∈ Finset.Icc 1 R) :
      0 < (f n).1 ∧ 0 < (f n).2 ∧ Squarefree (f n).2 :=
    (hf n).2 (by have := (Finset.mem_Icc.mp hn).1; omega)
  have hinj : Set.InjOn f (Finset.Icc 1 R : Set ℕ) := by
    intro n hn m hm hnm
    exact (hf n).1.trans ((congrArg (fun z : ℕ × ℕ => z.1^2*z.2) hnm).trans
      (hf m).1.symm)
  have hsub : (Finset.Icc 1 R).image f ⊆ S := by
    intro z hz
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hk, hd, hsf⟩ := hpos n hn
    have hkn : (f n).1 ≤ n := by
      calc
        (f n).1 ≤ (f n).1^2 := Nat.le_pow (by decide : 0 < 2)
        _ ≤ (f n).1^2*(f n).2 := Nat.le_mul_of_pos_right _ hd
        _ = n := (hf n).1.symm
    have hdn : (f n).2 ≤ n := by
      exact (Nat.le_mul_of_pos_left _ (pow_pos hk 2)).trans_eq (hf n).1.symm
    have hnR := (Finset.mem_Icc.mp hn).2
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk, hkn.trans hnR⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd, hdn.trans hnR⟩, hsf⟩⟩
  let g : ℕ × ℕ → ℝ := fun z => ((1 : ℝ)/(z.1 : ℝ)^2)*((1 : ℝ)/z.2)
  calc
    _ = ∑ n ∈ Finset.Icc 1 R, g (f n) := by
      apply Finset.sum_congr rfl
      intro n hn
      dsimp [g]
      conv_lhs => rw [(hf n).1]
      push_cast
      ring
    _ = ∑ z ∈ (Finset.Icc 1 R).image f, g z := (Finset.sum_image hinj).symm
    _ ≤ ∑ z ∈ S, g z := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro z hz hnot
      dsimp [g]
      positivity
    _ = _ := by
      simp only [S, D, g, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]

theorem oneRoot_unrestricted_harmonic_le (R : ℕ) :
    (harmonic R : ℝ) ≤
      2*(∑ d ∈ (Finset.Icc 1 R).filter Squarefree, (1 : ℝ)/(Nat.totient d : ℝ)) := by
  have hsquare : (∑ k ∈ Finset.Icc 1 R, (1 : ℝ)/(k : ℝ)^2) ≤ 2 := by
    simpa using paper_finite_inverse_square_tail_le_two_div (m := 1) (by norm_num)
      (Finset.Icc 1 R) (fun k hk => (Finset.mem_Icc.mp hk).1)
  have htotient : (∑ d ∈ (Finset.Icc 1 R).filter Squarefree, (1 : ℝ)/d) ≤
      ∑ d ∈ (Finset.Icc 1 R).filter Squarefree, (1 : ℝ)/(Nat.totient d : ℝ) := by
    apply Finset.sum_le_sum
    intro d hd
    have hdpos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    apply one_div_le_one_div_of_le
      (by exact_mod_cast Nat.totient_pos.mpr hdpos)
      (by exact_mod_cast Nat.totient_le d)
  have hharm : (harmonic R : ℝ) = ∑ n ∈ Finset.Icc 1 R, (1 : ℝ)/n := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  rw [hharm]
  calc
    _ ≤ _ := oneRoot_squarefree_harmonic_majorization R
    _ ≤ 2*(∑ d ∈ (Finset.Icc 1 R).filter Squarefree, (1 : ℝ)/d) :=
      mul_le_mul_of_nonneg_right hsquare (Finset.sum_nonneg (fun _ _ => by positivity))
    _ ≤ _ := mul_le_mul_of_nonneg_left htotient (by norm_num)

theorem oneRoot_unrestricted_log_le (R : ℕ) :
    Real.log (R : ℝ) ≤
      2*(∑ d ∈ (Finset.Icc 1 R).filter Squarefree, (1 : ℝ)/(Nat.totient d : ℝ)) := by
  by_cases hR : R = 0
  · simp [hR]
  · have hpos : 0 < (R : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hR
    calc
      _ ≤ Real.log (R+1 : ℕ) := Real.log_le_log hpos (by exact_mod_cast Nat.le_succ R)
      _ ≤ (harmonic R : ℝ) := log_add_one_le_harmonic R
      _ ≤ _ := oneRoot_unrestricted_harmonic_le R

#print axioms oneRoot_squarefree_harmonic_majorization
#print axioms oneRoot_unrestricted_harmonic_le
#print axioms oneRoot_unrestricted_log_le

end GoldbachChowla.TypeIIDefects
