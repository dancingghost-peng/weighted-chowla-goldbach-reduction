import Fractional.SelbergFinite

/-! Upward finite Mobius inversion on the actual divisor lattice.
This supplies the missing finite inverse transform rather than assuming
that a chosen lambda weight attains the Selberg quadratic minimum. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.PublicSupplement.Fractional

open Finset Nat ArithmeticFunction BoundingSieve

/-- Mobius cancellation on an upward interval in a divisor lattice. -/
theorem upward_mobius_interval (n l : ℕ) (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, if l ∣ d then muR (n / d) else 0) =
      if l = n then 1 else 0 := by
  by_cases hln : l ∣ n
  · have hflip :
        (∑ d ∈ n.divisors, if l ∣ d then muR (n / d) else 0) =
          ∑ d ∈ n.divisors, if l ∣ n / d then muR d else 0 := by
      calc
        _ = ∑ d ∈ n.divisors,
            if l ∣ n / d then muR (n / (n / d)) else 0 :=
          (Nat.sum_div_divisors n (fun d => if l ∣ d then muR (n / d) else 0)).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro d hd
          rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn]
    rw [hflip]
    have htest : ∀ d ∈ n.divisors, (l ∣ n / d) ↔ d ∣ n / l := by
      intro d hd
      rw [Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mem_divisors hd),
        Nat.dvd_div_iff_mul_dvd hln, Nat.mul_comm d l]
    calc
      _ = ∑ d ∈ n.divisors, if d ∣ n / l then muR d else 0 := by
        apply Finset.sum_congr rfl
        intro d hd
        simp only [htest d hd]
      _ = ∑ d ∈ (n / l).divisors, muR d := by
        rw [← Finset.sum_filter,
          Nat.divisors_filter_dvd_of_dvd hn (Nat.div_dvd_of_dvd hln)]
      _ = if n / l = 1 then 1 else 0 := sum_muR_divisors_indicator _
      _ = if l = n then 1 else 0 := by
        by_cases h : l = n
        · subst l
          simp [Nat.div_self (Nat.pos_of_ne_zero hn)]
        · have hq : n / l ≠ 1 := by
            intro heq
            have hm := Nat.div_mul_cancel hln
            rw [heq, one_mul] at hm
            exact h hm
          simp [h, hq]
  · have hne : l ≠ n := by
      intro heq
      subst l
      exact hln (dvd_refl n)
    rw [ite_eq_right hne]
    apply Finset.sum_eq_zero
    intro d hd
    have hld : ¬ l ∣ d := fun h => hln (h.trans (Nat.dvd_of_mem_divisors hd))
    simp [hld]

theorem upward_mobius_interval_in_P (P n l : ℕ) (hP : P ≠ 0) (hn : n ∣ P) :
    (∑ d ∈ P.divisors,
      if l ∣ d ∧ d ∣ n then muR (n / d) else 0) =
        if l = n then 1 else 0 := by
  calc
    _ = ∑ d ∈ P.divisors,
        if d ∣ n then (if l ∣ d then muR (n / d) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hld : l ∣ d <;> by_cases hdn : d ∣ n <;> simp [hld, hdn]
    _ = ∑ d ∈ n.divisors, if l ∣ d then muR (n / d) else 0 := by
      rw [← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hP hn]
    _ = _ := upward_mobius_interval n l (ne_zero_of_dvd_ne_zero hP hn)

/-- An explicit inverse weight for an arbitrary desired diagonal vector. -/
def inverseSelbergWeight (s : BoundingSieve) (y : ℕ → ℝ) (d : ℕ) : ℝ :=
  if d ∣ s.prodPrimes then (s.nu d)⁻¹ *
    ∑ r ∈ s.prodPrimes.divisors, if d ∣ r then muR (r / d) * y r else 0
  else 0

/-- The inverse is genuine: applying the actual divisor transform
recovers the prescribed vector on every sieve divisor. -/
theorem selbergTransform_inverse (s : BoundingSieve) (y : ℕ → ℝ)
    (l : ℕ) (hl : l ∈ s.prodPrimes.divisors) :
    selbergTransform s (inverseSelbergWeight s y) l = y l := by
  calc
    _ = ∑ d ∈ s.prodPrimes.divisors, ∑ r ∈ s.prodPrimes.divisors,
        if l ∣ d ∧ d ∣ r then muR (r / d) * y r else 0 := by
      unfold selbergTransform
      apply Finset.sum_congr rfl
      intro d hd
      have hdP := Nat.dvd_of_mem_divisors hd
      have hnu := BoundingSieve.nu_ne_zero (s := s) hdP
      by_cases hld : l ∣ d
      · rw [ite_eq_left hld, inverseSelbergWeight, ite_eq_left hdP,
          ← mul_assoc, mul_inv_cancel₀ hnu, one_mul]
        apply Finset.sum_congr rfl
        intro r hr
        simp [hld]
      · simp [hld]
    _ = ∑ r ∈ s.prodPrimes.divisors, y r *
        (∑ d ∈ s.prodPrimes.divisors,
          if l ∣ d ∧ d ∣ r then muR (r / d) else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      split_ifs <;> ring
    _ = ∑ r ∈ s.prodPrimes.divisors, y r * (if l = r then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [upward_mobius_interval_in_P s.prodPrimes r l
        (BoundingSieve.prodPrimes_ne_zero (s := s)) (Nat.dvd_of_mem_divisors hr)]
    _ = y l := by simp [mul_ite, hl]

theorem inverseSelbergWeight_zero_above (s : BoundingSieve) (y : ℕ → ℝ)
    (R d : ℕ) (hy : ∀ r : ℕ, R < r → y r = 0) (hd : R < d) :
    inverseSelbergWeight s y d = 0 := by
  unfold inverseSelbergWeight
  split_ifs
  · suffices hsum : (∑ r ∈ s.prodPrimes.divisors,
        if d ∣ r then muR (r / d) * y r else 0) = 0 by rw [hsum, mul_zero]
    apply Finset.sum_eq_zero
    intro r hr
    by_cases hdr : d ∣ r
    · have hle : d ≤ r := Nat.le_of_dvd (Nat.pos_of_mem_divisors hr) hdr
      simp [hdr, hy r (hd.trans_le hle)]
    · simp [hdr]
  · rfl

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.upward_mobius_interval
#print axioms GoldbachChowla.PublicSupplement.Fractional.selbergTransform_inverse
