import TypeIIDefects.ArithmeticKernel

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.TypeIIDefects

/-- Every nontrivial divisor is above a fixed integer cutoff. -/
def NontrivialDivisorsAbove (T q : ℕ) : Prop :=
  ∀ e : ℕ, e ∣ q → e ≠ 1 → T < e

/-- The usual roughness condition, stated only on prime divisors. -/
def PrimeFactorsAbove (T q : ℕ) : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ q → T < ℓ

theorem nontrivialDivisorsAbove_of_primeFactorsAbove (T q : ℕ)
    (hq : 0 < q) (hrough : PrimeFactorsAbove T q) : NontrivialDivisorsAbove T q := by
  intro e he he1
  have hepos : 0 < e := Nat.pos_of_dvd_of_pos he hq
  obtain ⟨ℓ, hℓ, hℓe⟩ := Nat.exists_prime_and_dvd he1
  exact lt_of_lt_of_le (hrough ℓ hℓ (dvd_trans hℓe he)) (Nat.le_of_dvd hepos hℓe)

theorem truncatedMangoldt_eq_zero_of_le (V v : ℕ) (hv : v ≤ V) :
    truncatedMangoldt V v = 0 := by
  unfold truncatedMangoldt
  apply Finset.sum_eq_zero
  intro e he
  have heV : e ≤ V := (Nat.divisor_le he).trans hv
  simp [not_lt.mpr heV]

theorem truncatedMangoldt_eq_log_of_divisor_rough (T V q v : ℕ)
    (hV : V ≤ T) (hv : v ∣ q) (hrough : NontrivialDivisorsAbove T q) :
    truncatedMangoldt V v = Real.log (v : ℝ) := by
  calc
    _ = ∑ e ∈ v.divisors, ArithmeticFunction.vonMangoldt e := by
      apply Finset.sum_congr rfl
      intro e he
      by_cases he1 : e = 1
      · simp [he1]
      · have heV : V < e := lt_of_le_of_lt hV
          (hrough e (dvd_trans (Nat.dvd_of_mem_divisors he) hv) he1)
        simp [heV]
    _ = _ := ArithmeticFunction.vonMangoldt_sum

/-- The actual finite quotient coefficient, including both Vaughan guards.
This is a sum over all divisors, not a statement about an arbitrary dyadic subbox. -/
def divisorTypeIICoefficient (U V q : ℕ) : ℝ :=
  ∑ d ∈ q.divisors, if U < d ∧ V < q / d then
    muR d * truncatedMangoldt V (q / d) else 0

/-- The second guard can be removed because the genuine truncated Mangoldt
sum already vanishes below that guard. -/
theorem divisorTypeIICoefficient_eq_without_second_guard (U V q : ℕ) :
    divisorTypeIICoefficient U V q =
      ∑ d ∈ q.divisors, if U < d then muR d * truncatedMangoldt V (q / d) else 0 := by
  unfold divisorTypeIICoefficient
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hU : U < d
  · by_cases hV : V < q / d
    · simp [hU, hV]
    · have hb := truncatedMangoldt_eq_zero_of_le V (q / d) (Nat.le_of_not_gt hV)
      simp [hU, hV, hb]
  · simp [hU]

/-- The classical exact `mu * log = Lambda` identity in quotient-divisor form. -/
theorem sum_muR_log_quotient (q : ℕ) :
    (∑ d ∈ q.divisors, muR d * Real.log ((q / d : ℕ) : ℝ)) =
      ArithmeticFunction.vonMangoldt q := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f q)
    ArithmeticFunction.moebius_mul_log_eq_vonMangoldt
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.log_apply] at h
  rw [Nat.sum_divisorsAntidiagonal
    (fun d v => (ArithmeticFunction.moebius d : ℝ) * Real.log (v : ℝ))] at h
  simpa only [muR] using h

/-- Full, finite rough-quotient coefficient identity. No new prime, squarefree,
or coprimality masks are added to the Vaughan divisor variables. -/
theorem divisorTypeIICoefficient_eq_vonMangoldt_sub_log (U V q : ℕ)
    (hq : 1 < q) (hU : 1 ≤ U) (_hV : 1 ≤ V)
    (hrough : NontrivialDivisorsAbove (max U V) q) :
    divisorTypeIICoefficient U V q =
      ArithmeticFunction.vonMangoldt q - Real.log (q : ℝ) := by
  have hq0 : q ≠ 0 := by omega
  rw [divisorTypeIICoefficient_eq_without_second_guard]
  calc
    _ = (∑ d ∈ q.divisors, muR d * Real.log ((q / d : ℕ) : ℝ)) -
        (∑ d ∈ q.divisors, if d = 1 then Real.log (q : ℝ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro d hd
      have hquot : q / d ∣ q := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)
      have hb := truncatedMangoldt_eq_log_of_divisor_rough (max U V) V q (q / d)
        (le_max_right U V) hquot hrough
      by_cases hd1 : d = 1
      · subst d
        have hnot : ¬ U < 1 := by omega
        simp [hnot, muR]
      · have hdU : U < d := lt_of_le_of_lt (le_max_left U V)
          (hrough d (Nat.dvd_of_mem_divisors hd) hd1)
        simp [hdU, hd1, hb]
    _ = _ := by
      rw [sum_muR_log_quotient]
      simp [Nat.one_mem_divisors.mpr hq0]

theorem divisorTypeIICoefficient_eq_of_primeFactorsAbove (U V q : ℕ)
    (hq : 1 < q) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hrough : PrimeFactorsAbove (max U V) q) :
    divisorTypeIICoefficient U V q =
      ArithmeticFunction.vonMangoldt q - Real.log (q : ℝ) :=
  divisorTypeIICoefficient_eq_vonMangoldt_sub_log U V q hq hU hV
    (nontrivialDivisorsAbove_of_primeFactorsAbove (max U V) q (by omega) hrough)

theorem divisorTypeIICoefficient_eq_neg_log_of_not_primePow (U V q : ℕ)
    (hq : 1 < q) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hrough : PrimeFactorsAbove (max U V) q) (hpow : ¬ IsPrimePow q) :
    divisorTypeIICoefficient U V q = -Real.log (q : ℝ) := by
  rw [divisorTypeIICoefficient_eq_of_primeFactorsAbove U V q hq hU hV hrough,
    ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpow]
  simp

theorem divisorTypeIICoefficient_eq_zero_of_prime (U V q : ℕ)
    (hq : q.Prime) (hU : 1 ≤ U) (hV : 1 ≤ V) (hlarge : max U V < q) :
    divisorTypeIICoefficient U V q = 0 := by
  have hrough : PrimeFactorsAbove (max U V) q := by
    intro ℓ hℓ hℓq
    rcases (Nat.dvd_prime hq).mp hℓq with h1 | heq
    · exact (hℓ.ne_one h1).elim
    · simpa [heq] using hlarge
  rw [divisorTypeIICoefficient_eq_of_primeFactorsAbove U V q hq.one_lt hU hV hrough,
    ArithmeticFunction.vonMangoldt_apply_prime hq]
  ring

/-- The normalized, completely aggregated rough-composite coefficient is -1.
This does not assert the same identity for an arbitrary selected dyadic box. -/
theorem divisorTypeIICoefficient_div_log_eq_neg_one (U V q : ℕ)
    (hq : 1 < q) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hrough : PrimeFactorsAbove (max U V) q) (hpow : ¬ IsPrimePow q) :
    divisorTypeIICoefficient U V q / Real.log (q : ℝ) = -1 := by
  rw [divisorTypeIICoefficient_eq_neg_log_of_not_primePow U V q hq hU hV hrough hpow]
  have hlog : Real.log (q : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast hq))
  simp [hlog]

/-- Distinct prime factors give a concrete rough semiprime instance. -/
theorem divisorTypeIICoefficient_eq_neg_log_of_distinct_primes (U V r t : ℕ)
    (hr : r.Prime) (ht : t.Prime) (hne : r ≠ t)
    (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hrlarge : max U V < r) (htlarge : max U V < t) :
    divisorTypeIICoefficient U V (r * t) = -Real.log ((r * t : ℕ) : ℝ) := by
  have hrough : PrimeFactorsAbove (max U V) (r * t) := by
    intro ℓ hℓ hℓrt
    rcases hℓ.dvd_mul.mp hℓrt with hℓr | hℓt
    · rcases (Nat.dvd_prime hr).mp hℓr with h1 | heq
      · exact (hℓ.ne_one h1).elim
      · simpa [heq] using hrlarge
    · rcases (Nat.dvd_prime ht).mp hℓt with h1 | heq
      · exact (hℓ.ne_one h1).elim
      · simpa [heq] using htlarge
  have hsq : Squarefree (r * t) :=
    (Nat.squarefree_mul ((Nat.coprime_primes hr ht).mpr hne)).mpr
      ⟨hr.squarefree, ht.squarefree⟩
  have hpow : ¬ IsPrimePow (r * t) := by
    intro h
    exact Nat.not_prime_mul hr.ne_one ht.ne_one
      (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hsq, h⟩)
  have hq : 1 < r * t :=
    lt_of_lt_of_le hr.one_lt (Nat.le_mul_of_pos_right r ht.pos)
  exact divisorTypeIICoefficient_eq_neg_log_of_not_primePow U V (r * t)
    hq hU hV hrough hpow

/-- The full finite divisor aggregation of the actual old-source entries. -/
def divisorActualTypeIISum (s : Shell) (N p U V q : ℕ) : ℝ :=
  ∑ d ∈ q.divisors, if U < d ∧ V < q / d then
    muR d * rawTypeIIEntry s N p V d (q / d) else 0

theorem divisorActualTypeIISum_eq_coefficient (s : Shell) (N p U V q : ℕ) :
    divisorActualTypeIISum s N p U V q =
      (divisorTypeIICoefficient U V q / Real.log (q : ℝ)) *
        actualSource s N (N - p * q) := by
  unfold divisorActualTypeIISum divisorTypeIICoefficient
  rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hcut : U < d ∧ V < q / d
  · simp only [if_pos hcut]
    have hprod : d * (q / d) = q := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hp : p * d * (q / d) = p * q := by rw [Nat.mul_assoc, hprod]
    simp only [rawTypeIIEntry, hprod, hp]
    ring
  · simp [hcut]

/-- A fully aggregated rough non-prime-power quotient contributes the negative
actual source exactly. This is not a new estimate for its reflected sum. -/
theorem divisorActualTypeIISum_eq_neg_source (s : Shell) (N p U V q : ℕ)
    (hq : 1 < q) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hrough : PrimeFactorsAbove (max U V) q) (hpow : ¬ IsPrimePow q) :
    divisorActualTypeIISum s N p U V q = -actualSource s N (N - p * q) := by
  rw [divisorActualTypeIISum_eq_coefficient,
    divisorTypeIICoefficient_div_log_eq_neg_one U V q hq hU hV hrough hpow]
  ring

#print axioms sum_muR_log_quotient
#print axioms divisorTypeIICoefficient_eq_of_primeFactorsAbove
#print axioms divisorTypeIICoefficient_div_log_eq_neg_one
#print axioms divisorTypeIICoefficient_eq_neg_log_of_distinct_primes
#print axioms divisorActualTypeIISum_eq_neg_source

end GoldbachChowla.TypeIIDefects
