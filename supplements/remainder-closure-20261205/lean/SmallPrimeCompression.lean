import TypeIIDefects.RoughCoefficient
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic

/-!
Finite compression of the genuine complete quotient coefficient.
The source, its sign and all reflection masks are retained.  No analytic
small-budget estimate is asserted by this module.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.TypeIIDefects

def cutoffMangoldtFunction (V : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun e => if V < e then ArithmeticFunction.vonMangoldt e else 0, by simp⟩

theorem truncatedMangoldt_eq_zeta_convolution (V v : ℕ) :
    truncatedMangoldt V v =
      ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * cutoffMangoldtFunction V) v := by
  rw [ArithmeticFunction.coe_zeta_mul_apply]
  rfl

theorem sum_muR_truncatedMangoldt (V q : ℕ) :
    (∑ d ∈ q.divisors, muR d * truncatedMangoldt V (q / d)) =
      if V < q then ArithmeticFunction.vonMangoldt q else 0 := by
  have hid : (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
      ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * cutoffMangoldtFunction V) =
      cutoffMangoldtFunction V := by
    rw [← mul_assoc, ArithmeticFunction.coe_moebius_mul_coe_zeta, one_mul]
  have h := congrArg (fun f : ArithmeticFunction ℝ => f q) hid
  rw [ArithmeticFunction.mul_apply] at h
  simp only [ArithmeticFunction.intCoe_apply] at h
  rw [Nat.sum_divisorsAntidiagonal
    (fun d v => (ArithmeticFunction.moebius d : ℝ) *
      (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * cutoffMangoldtFunction V) v))] at h
  simp_rw [← truncatedMangoldt_eq_zeta_convolution] at h
  change (∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) *
    truncatedMangoldt V (q / d)) =
    (if V < q then ArithmeticFunction.vonMangoldt q else 0) at h
  simpa only [muR] using h

theorem divisorTypeIICoefficient_eq_short_complement (U V q : ℕ) :
    divisorTypeIICoefficient U V q =
      (if V < q then ArithmeticFunction.vonMangoldt q else 0) -
      ∑ d ∈ q.divisors, if d ≤ U then muR d * truncatedMangoldt V (q / d) else 0 := by
  rw [divisorTypeIICoefficient_eq_without_second_guard,
    ← sum_muR_truncatedMangoldt, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases h : d ≤ U <;> simp [h, Nat.not_lt.mpr, Nat.lt_of_not_ge]

theorem truncatedMangoldt_eq_sum_primePow (V v : ℕ) :
    truncatedMangoldt V v =
      ∑ e ∈ v.divisors.filter IsPrimePow,
        if V < e then ArithmeticFunction.vonMangoldt e else 0 := by
  rw [Finset.sum_filter]
  unfold truncatedMangoldt
  apply Finset.sum_congr rfl
  intro e he
  by_cases hp : IsPrimePow e
  · simp [hp]
  · simp [hp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp]

theorem truncatedMangoldt_mul_of_coprime (V A B : ℕ) (hAB : A.Coprime B) :
    truncatedMangoldt V (A * B) = truncatedMangoldt V A + truncatedMangoldt V B := by
  simp_rw [truncatedMangoldt_eq_sum_primePow]
  rw [Nat.mul_divisors_filter_prime_pow hAB, Finset.filter_union]
  apply Finset.sum_union
  apply Finset.disjoint_left.mpr
  intro e heA heB
  have hA := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp heA).1
  have hB := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp heB).1
  have he1 : e = 1 := Nat.eq_one_of_dvd_coprimes hAB hA hB
  exact not_isPrimePow_one (he1 ▸ (Finset.mem_filter.mp heA).2)

/-- A divisor below the cutoff cannot contain a prime from the rough part. -/
theorem small_divisor_dvd_left_of_rough_right (U A B d : ℕ)
    (hdpos : 0 < d) (hd : d ∣ A * B) (hdU : d ≤ U)
    (hrough : PrimeFactorsAbove U B) : d ∣ A := by
  have hcop : d.Coprime B := by
    by_contra hn
    obtain ⟨ell, hp, hld, hlB⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact (not_lt_of_ge ((Nat.le_of_dvd hdpos hld).trans hdU))
      (hrough ell hp hlB)
  exact hcop.dvd_of_dvd_mul_right hd

def shortMoebiusDivisorSum (U A : ℕ) : ℝ :=
  ∑ d ∈ A.divisors, if d ≤ U then muR d else 0

/-- No small-part prime-power above U carries a Mangoldt contribution.
This allows repeated small primes; squarefreeness is not assumed. -/
def NoLargeMangoldtDivisor (U A : ℕ) : Prop :=
  ∀ e : ℕ, e ∣ A → U < e → ArithmeticFunction.vonMangoldt e = 0

theorem noLargeMangoldtDivisor_of_le (U A : ℕ) (hA : 0 < A) (hAU : A ≤ U) :
    NoLargeMangoldtDivisor U A := by
  intro e he hU
  exact (not_lt_of_ge ((Nat.le_of_dvd hA he).trans hAU) hU).elim

theorem truncatedMangoldt_eq_zero_of_noLarge (U A : ℕ)
    (hA : NoLargeMangoldtDivisor U A) : truncatedMangoldt U A = 0 := by
  unfold truncatedMangoldt
  apply Finset.sum_eq_zero
  intro e he
  by_cases hU : U < e
  · simp [hU, hA e (Nat.dvd_of_mem_divisors he) hU]
  · simp [hU]

theorem short_quotient_truncatedMangoldt_eq_log_rough (U A B d : ℕ)
    (hAB : A.Coprime B) (hdA : d ∣ A)
    (hgood : NoLargeMangoldtDivisor U A)
    (hrough : PrimeFactorsAbove U B) (hB : 0 < B) :
    truncatedMangoldt U (A * B / d) = Real.log (B : ℝ) := by
  have hquot : A * B / d = (A / d) * B := by
    simpa only [Nat.mul_comm] using Nat.mul_div_assoc B hdA
  rw [hquot, truncatedMangoldt_mul_of_coprime U (A / d) B
    (hAB.of_dvd_left (Nat.div_dvd_of_dvd hdA))]
  have hsmall : NoLargeMangoldtDivisor U (A / d) := by
    intro e he hU
    exact hgood e (dvd_trans he (Nat.div_dvd_of_dvd hdA)) hU
  rw [truncatedMangoldt_eq_zero_of_noLarge U (A / d) hsmall,
    zero_add]
  exact truncatedMangoldt_eq_log_of_divisor_rough U U B B le_rfl (dvd_refl B)
    (nontrivialDivisorsAbove_of_primeFactorsAbove U B hB hrough)

theorem shortMoebiusDivisorSum_eq_zero_of_le (U A : ℕ)
    (hA : 1 < A) (hAU : A ≤ U) : shortMoebiusDivisorSum U A = 0 := by
  have hsum : (∑ d ∈ A.divisors, muR d) = 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℝ => f A)
      (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
    rw [ArithmeticFunction.coe_mul_zeta_apply] at h
    simpa [muR, ArithmeticFunction.one_apply, show A ≠ 1 by omega] using h
  unfold shortMoebiusDivisorSum
  convert hsum using 1
  apply Finset.sum_congr rfl
  intro d hd
  simp [((Nat.divisor_le hd).trans hAU)]

/-- Complete actual quotient compression, including all arithmetic masks
through the original source.  A,B are arbitrary coprime positive integers
with a rough right part and the explicitly stated prime-power condition. -/
theorem divisorTypeIICoefficient_smooth_rough_compression (U A B : ℕ)
    (hA : 0 < A) (hB : 0 < B) (hAB : A.Coprime B)
    (hgood : NoLargeMangoldtDivisor U A) (hrough : PrimeFactorsAbove U B) :
    divisorTypeIICoefficient U U (A * B) =
      (if U < A * B then ArithmeticFunction.vonMangoldt (A * B) else 0) -
      Real.log (B : ℝ) * shortMoebiusDivisorSum U A := by
  rw [divisorTypeIICoefficient_eq_short_complement]
  congr 1
  have hsets : ((A * B).divisors.filter fun d => d ≤ U) =
      A.divisors.filter (fun d => d ≤ U) := by
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hd, hU⟩
      have hdpos := Nat.pos_of_mem_divisors hd
      exact ⟨Nat.mem_divisors.mpr
        ⟨small_divisor_dvd_left_of_rough_right U A B d hdpos
          (Nat.dvd_of_mem_divisors hd) hU hrough, hA.ne'⟩, hU⟩
    · rintro ⟨hd, hU⟩
      exact ⟨Nat.mem_divisors.mpr
        ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hd) B,
          Nat.ne_of_gt (Nat.mul_pos hA hB)⟩, hU⟩
  rw [← Finset.sum_filter, hsets]
  unfold shortMoebiusDivisorSum
  rw [← Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [short_quotient_truncatedMangoldt_eq_log_rough U A B d hAB
    (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1) hgood hrough hB]
  ring

theorem not_isPrimePow_mul_of_coprime (A B : ℕ)
    (hA : 1 < A) (hB : 1 < B) (hAB : A.Coprime B) : ¬ IsPrimePow (A * B) := by
  intro hp
  rcases (hAB.isPrimePow_dvd_mul hp).mp (dvd_refl (A * B)) with h | h
  · have hh := Nat.le_of_dvd (by omega : 0 < A) h
    nlinarith
  · have hh := Nat.le_of_dvd (by omega : 0 < B) h
    nlinarith

theorem divisorTypeIICoefficient_eq_zero_of_small_part (U A B : ℕ)
    (hA : 1 < A) (hAU : A ≤ U) (hB : 1 < B)
    (hAB : A.Coprime B) (hrough : PrimeFactorsAbove U B) :
    divisorTypeIICoefficient U U (A * B) = 0 := by
  rw [divisorTypeIICoefficient_smooth_rough_compression U A B (by omega) (by omega)
    hAB (noLargeMangoldtDivisor_of_le U A (by omega) hAU) hrough,
    shortMoebiusDivisorSum_eq_zero_of_le U A hA hAU,
    ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
      (not_isPrimePow_mul_of_coprime A B hA hB hAB)]
  simp

theorem divisorActualTypeIISum_eq_zero_of_small_part (s : Shell) (N p U A B : ℕ)
    (hA : 1 < A) (hAU : A ≤ U) (hB : 1 < B)
    (hAB : A.Coprime B) (hrough : PrimeFactorsAbove U B) :
    divisorActualTypeIISum s N p U U (A * B) = 0 := by
  rw [divisorActualTypeIISum_eq_coefficient,
    divisorTypeIICoefficient_eq_zero_of_small_part U A B hA hAU hB hAB hrough]
  simp

/-- The elementary envelope used to pay exceptional complete quotient
fibres. This is a divisor count, not a small-budget estimate. -/
theorem divisorTypeIICoefficient_abs_le_divisor_card_log (U V q : ℕ)
    (hq : 0 < q) :
    |divisorTypeIICoefficient U V q| ≤
      (q.divisors.card : ℝ) * Real.log (q : ℝ) := by
  rw [divisorTypeIICoefficient_eq_without_second_guard]
  calc
    _ ≤ ∑ d ∈ q.divisors,
        |if U < d then muR d * truncatedMangoldt V (q / d) else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ q.divisors, Real.log (q : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      by_cases hU : U < d
      · rw [if_pos hU, abs_mul,
          abs_of_nonneg (truncatedMangoldt_nonneg V (q / d))]
        have hmu : |muR d| ≤ 1 := by
          unfold muR
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
        have hb := truncatedMangoldt_nonneg V (q / d)
        have hdpos := Nat.pos_of_mem_divisors hd
        have hquotpos : 0 < q / d := Nat.div_pos (Nat.divisor_le hd) hdpos
        have hquotle : q / d ≤ q := Nat.div_le_self q d
        calc
          _ ≤ 1 * truncatedMangoldt V (q / d) :=
            mul_le_mul_of_nonneg_right hmu hb
          _ ≤ Real.log ((q / d : ℕ) : ℝ) := by
            simpa using truncatedMangoldt_le_log V (q / d)
          _ ≤ Real.log (q : ℝ) := Real.log_le_log
            (by exact_mod_cast hquotpos) (by exact_mod_cast hquotle)
      · simp [hU, Real.log_natCast_nonneg]
    _ = _ := by simp

#print axioms sum_muR_truncatedMangoldt
#print axioms divisorTypeIICoefficient_smooth_rough_compression
#print axioms divisorActualTypeIISum_eq_zero_of_small_part

end GoldbachChowla.TypeIIDefects
