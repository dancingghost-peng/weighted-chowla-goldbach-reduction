import GoldbachChowla.Basic.Arithmetic
import Mathlib.Data.Nat.Squarefree

/-! The actual finite square-divisor expansion of the actual Möbius square.
The proof uses the square-times-squarefree decomposition of a positive
integer; no distribution estimate or infinite expansion is assumed. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

/-- The squarefree cofactor contributes at most one to each prime exponent,
so it cannot supply an additional square-divisor root. -/
theorem square_dvd_sq_mul_squarefree_iff (a b d : ℕ)
    (ha : Squarefree a) (hb : b ≠ 0) :
    d ^ 2 ∣ b ^ 2 * a ↔ d ∣ b := by
  constructor
  · intro hd
    have hprod : b ^ 2 * a ≠ 0 := mul_ne_zero (pow_ne_zero 2 hb) ha.ne_zero
    have hd0 : d ≠ 0 := by
      intro hzero
      subst d
      apply hprod
      simpa only [zero_pow (by decide : 2 ≠ 0), zero_dvd_iff] using hd
    apply (Nat.factorization_le_iff_dvd hd0 hb).mp
    intro p
    have hfac := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd0) hprod).mpr hd p
    simp only [Nat.factorization_mul (pow_ne_zero 2 hb) ha.ne_zero,
      Nat.factorization_pow, two_nsmul, Finsupp.add_apply] at hfac
    have haone := ha.natFactorization_le_one p
    omega
  · intro hd
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd 2) a

theorem squareRootDivisors_sq_mul_squarefree (a b : ℕ)
    (ha : Squarefree a) (hb : b ≠ 0) :
    (b ^ 2 * a).divisors.filter (fun d => d ^ 2 ∣ b ^ 2 * a) = b.divisors := by
  have hprod : b ^ 2 * a ≠ 0 := mul_ne_zero (pow_ne_zero 2 hb) ha.ne_zero
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨_, hd⟩
    exact ⟨(square_dvd_sq_mul_squarefree_iff a b d ha hb).mp hd, hb⟩
  · rintro ⟨hd, _⟩
    have hsq := (square_dvd_sq_mul_squarefree_iff a b d ha hb).mpr hd
    exact ⟨⟨(dvd_pow_self d (by decide : 2 ≠ 0)).trans hsq, hprod⟩, hsq⟩

theorem sum_muR_divisors_indicator (m : ℕ) :
    (∑ d ∈ m.divisors, muR d) = if m = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f m)
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  unfold muR
  exact_mod_cast h

/-- Exact square-divisor expansion, including all actual zero Möbius terms. -/
theorem muR_sq_eq_sum_square_divisors (m : ℕ) (hm : 0 < m) :
    muR m ^ 2 = ∑ b ∈ m.divisors.filter (fun b => b ^ 2 ∣ m), muR b := by
  obtain ⟨a, b, _, hb, hrep, ha⟩ := Nat.sq_mul_squarefree_of_pos hm
  rw [← hrep, squareRootDivisors_sq_mul_squarefree a b ha hb.ne',
    sum_muR_divisors_indicator]
  by_cases hb1 : b = 1
  · subst b
    simp only [one_pow, one_mul]
    unfold muR
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree ha
  · rw [if_neg hb1]
    have hnot : ¬ Squarefree (b ^ 2 * a) := by
      intro hs
      have hu : IsUnit b := hs b (by
        rw [← sq]
        exact dvd_mul_right (b ^ 2) a)
      exact hb1 (Nat.isUnit_iff.mp hu)
    simp [muR, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot]

theorem square_divisors_eq_positive_range (m : ℕ) (hm : 0 < m) :
    m.divisors.filter (fun b => b ^ 2 ∣ m) =
      (Finset.Icc 1 m).filter (fun b => b ^ 2 ∣ m) := by
  ext b
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hb, hm0⟩, hsq⟩
    have hbpos := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hb, hm0⟩)
    exact ⟨⟨hbpos, Nat.le_of_dvd hm hb⟩, hsq⟩
  · rintro ⟨⟨hbpos, _⟩, hsq⟩
    exact ⟨⟨(dvd_pow_self b (by decide : 2 ≠ 0)).trans hsq, hm.ne'⟩, hsq⟩

theorem muR_sq_eq_sum_square_positive_range (m : ℕ) (hm : 0 < m) :
    muR m ^ 2 = ∑ b ∈ (Finset.Icc 1 m).filter (fun b => b ^ 2 ∣ m), muR b := by
  rw [← square_divisors_eq_positive_range m hm]
  exact muR_sq_eq_sum_square_divisors m hm

end GoldbachChowla
