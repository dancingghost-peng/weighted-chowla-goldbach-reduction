import TypeIIDefects.ActualTypeII
import GoldbachChowla.Analytic.TotientSummatory
import Mathlib.Tactic

/-!
# Summing original-source row counts over an actual Type II rectangle

These counting statements concern the original arithmetic source. They do not
apply its support estimate to a centered residual, which may have new nonzero
entries. The finite row-to-rectangle step retains the complete totient factor.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.TypeIIDefects

def typeIITotientRatio (n : ℕ) : ℝ := (n : ℝ) / (n.totient : ℝ)

theorem typeIITotientRatio_nonneg (n : ℕ) : 0 ≤ typeIITotientRatio n := by
  unfold typeIITotientRatio
  positivity

theorem typeIITotientRatio_mul_le (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    typeIITotientRatio (a*b) ≤ typeIITotientRatio a * typeIITotientRatio b := by
  have hpa : (0 : ℝ) < a.totient := by exact_mod_cast Nat.totient_pos.mpr ha
  have hpb : (0 : ℝ) < b.totient := by exact_mod_cast Nat.totient_pos.mpr hb
  have hmult : (a.totient : ℝ) * b.totient ≤ (a*b).totient := by
    exact_mod_cast Nat.totient_super_multiplicative a b
  unfold typeIITotientRatio
  calc
    _ ≤ ((a*b : ℕ) : ℝ) / ((a.totient : ℝ) * b.totient) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hpa hpb) hmult
    _ = _ := by push_cast; ring

theorem typeIITotientRatio_prime_le_two (p : ℕ) (hp : p.Prime) :
    typeIITotientRatio p ≤ 2 := by
  have hphi : (0 : ℝ) < p.totient := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  have h : p ≤ 2 * p.totient := by rw [Nat.totient_prime hp]; have := hp.two_le; omega
  unfold typeIITotientRatio
  apply (div_le_iff₀ hphi).mpr
  exact_mod_cast h

theorem typeIITotientRatio_prime_mul_le (p d : ℕ) (hp : p.Prime) (hd : 0 < d) :
    typeIITotientRatio (p*d) ≤ 2 * typeIITotientRatio d :=
  (typeIITotientRatio_mul_le p d hp.pos hd).trans
    (mul_le_mul_of_nonneg_right (typeIITotientRatio_prime_le_two p hp)
      (typeIITotientRatio_nonneg d))

theorem sum_typeIITotientRatio_Ico_le (M : ℕ) (_hM : 1 ≤ M) :
    (∑ d ∈ Finset.Ico M (2*M), typeIITotientRatio d) ≤ 2 * Real.exp 1 * M := by
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 (2*M), typeIITotientRatio d := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        obtain ⟨hd1, hd2⟩ := Finset.mem_Ico.mp hd
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro d hd hnot
        exact typeIITotientRatio_nonneg d
    _ ≤ Real.exp 1 * (2*M : ℕ) := paper_sum_totient_ratio_le_exp_one (2*M)
    _ = _ := by push_cast; ring

theorem sum_typeIITotientRatio_prime_Ico_le (p M : ℕ) (hp : p.Prime) (hM : 1 ≤ M) :
    (∑ d ∈ Finset.Ico M (2*M), typeIITotientRatio (p*d)) ≤
      4 * Real.exp 1 * M := by
  calc
    _ ≤ ∑ d ∈ Finset.Ico M (2*M), 2 * typeIITotientRatio d := by
      apply Finset.sum_le_sum
      intro d hd
      exact typeIITotientRatio_prime_mul_le p d hp
        (by have := (Finset.mem_Ico.mp hd).1; omega)
    _ = 2 * ∑ d ∈ Finset.Ico M (2*M), typeIITotientRatio d := by rw [Finset.mul_sum]
    _ ≤ 2 * (2 * Real.exp 1 * M) := mul_le_mul_of_nonneg_left
      (sum_typeIITotientRatio_Ico_le M hM) (by norm_num)
    _ = _ := by ring

def originalSourceRow (s : Shell) (N A : ℕ) (vs : Finset ℕ) : Finset ℕ :=
  vs.filter fun v => actualSource s N (N-A*v) ≠ 0

theorem actualTypeIISupport_card_le_sum_original_rows (s : Shell) (N p V : ℕ)
    (ds vs : Finset ℕ) :
    (actualTypeIISupport s N p V ds vs).card ≤
      ∑ d ∈ ds, (originalSourceRow s N (p*d) vs).card := by
  let t := (TypeIIBox ds vs).filter fun z => actualSource s N (N-p*z.1*z.2) ≠ 0
  have hsub : actualTypeIISupport s N p V ds vs ⊆ t := by
    intro z hz
    obtain ⟨hzbox, hzn⟩ := (mem_actualTypeIISupport s N p V ds vs z).mp hz
    exact Finset.mem_filter.mpr ⟨hzbox, rawTypeIIEntry_nonzero_source s N p V z.1 z.2 hzn⟩
  calc
    _ ≤ t.card := Finset.card_le_card hsub
    _ = _ := by
      simp only [t, TypeIIBox, originalSourceRow, Finset.card_eq_sum_ones,
        Finset.sum_filter, Finset.product_eq_sprod]
      exact Finset.sum_product ds vs
        (fun z : ℕ × ℕ => if actualSource s N (N-p*z.1*z.2) ≠ 0 then (1 : ℕ) else 0)

/-- Finite averaging of an actual row bound. The eventual one-root sieve
supplies the row estimates; no centered residual appears in this statement. -/
theorem actualTypeIISupport_card_le_of_original_row_bound
    (s : Shell) (N p V M H : ℕ) (C E : ℝ)
    (hp : p.Prime) (hM : 1 ≤ M) (hN : 1 < N) (hC : 0 ≤ C)
    (hrow : ∀ d ∈ Finset.Ico M (2*M),
      ((originalSourceRow s N (p*d) (Finset.Ico H (2*H))).card : ℝ) ≤
        C * H * typeIITotientRatio (p*d) / Real.log (N : ℝ) + E) :
    ((actualTypeIISupport s N p V (Finset.Ico M (2*M)) (Finset.Ico H (2*H))).card : ℝ) ≤
      4 * C * Real.exp 1 * M * H / Real.log (N : ℝ) + M * E := by
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hcard : (Finset.Ico M (2*M)).card = M := by simp only [Nat.card_Ico]; omega
  calc
    _ ≤ ∑ d ∈ Finset.Ico M (2*M),
        ((originalSourceRow s N (p*d) (Finset.Ico H (2*H))).card : ℝ) := by
      exact_mod_cast actualTypeIISupport_card_le_sum_original_rows s N p V
        (Finset.Ico M (2*M)) (Finset.Ico H (2*H))
    _ ≤ ∑ d ∈ Finset.Ico M (2*M),
        (C * H * typeIITotientRatio (p*d) / Real.log (N : ℝ) + E) :=
      Finset.sum_le_sum hrow
    _ = (C * H / Real.log (N : ℝ)) *
        (∑ d ∈ Finset.Ico M (2*M), typeIITotientRatio (p*d)) + M * E := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, hcard, nsmul_eq_mul]
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro d hd
      ring
    _ ≤ (C * H / Real.log (N : ℝ)) * (4 * Real.exp 1 * M) + M * E := by
      gcongr
      exact sum_typeIITotientRatio_prime_Ico_le p M hp hM
    _ = _ := by ring

end GoldbachChowla.TypeIIDefects
