import GoldbachChowla.Source.SmallFactor

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

theorem integerDivisorWeight_small_mul_rough (n a b : ℕ) (hn : 1 < n)
    (ha : a ∈ (smallPart n n).divisors) (hb : b ∈ (roughPart n n).divisors)
    (hcoag : CoagulationRegion (logVector n n)) :
    integerDivisorWeight n (a*b) = muR a * explicitWeight (logVector b n) := by
  have ha0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors ha)
  have hb0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hb)
  have had := Nat.dvd_of_mem_divisors ha
  have hbd := Nat.dvd_of_mem_divisors hb
  have habd : a*b ∣ n := by
    have h := Nat.mul_dvd_mul had hbd
    rwa [smallPart_mul_roughPart n n (by omega)] at h
  rw [integerDivisorWeight_eq_uncut_of_coagulation n (a*b) hn habd
    (mul_ne_zero ha0 hb0) hcoag, smallPart_mul n a b ha0 hb0,
    roughPart_mul n a b ha0 hb0,
    smallPart_eq_self_of_dvd_smallPart n a n had,
    smallPart_eq_one_of_dvd_roughPart n b n hbd,
    roughPart_eq_one_of_dvd_smallPart n a n had,
    roughPart_eq_self_of_dvd_roughPart n b n hbd]
  simp

/-- Exact integer factorization, before making any reflected-correlation estimate. -/
theorem integerWeight_small_rough_factorization (n : ℕ) (hn : 1 < n)
    (hcoag : CoagulationRegion (logVector n n)) :
    integerWeight n =
      (∑ a ∈ (smallPart n n).divisors, muR a) *
      (∑ b ∈ (roughPart n n).divisors, explicitWeight (logVector b n)) := by
  unfold integerWeight
  rw [if_neg (not_le.mpr hn)]
  have hsplit := sum_divisors_coprime_product (smallPart n n) (roughPart n n)
    (smallPart_coprime_roughPart n n) (integerDivisorWeight n)
  rw [smallPart_mul_roughPart n n (by omega)] at hsplit
  rw [hsplit]
  calc
    _ = ∑ a ∈ (smallPart n n).divisors, ∑ b ∈ (roughPart n n).divisors,
        muR a * explicitWeight (logVector b n) := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      exact integerDivisorWeight_small_mul_rough n a b hn ha hb hcoag
    _ = _ := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

theorem sum_muR_divisors_eq_zero (m : ℕ) (hm : m ≠ 1) :
    (∑ a ∈ m.divisors, muR a) = 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f m)
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply_ne hm] at h
  unfold muR
  exact_mod_cast h

theorem integerWeight_zero_of_smallPart_ne_one (n : ℕ) (hn : 1 < n)
    (hcoag : CoagulationRegion (logVector n n)) (hs : smallPart n n ≠ 1) :
    integerWeight n = 0 := by
  rw [integerWeight_small_rough_factorization n hn hcoag, sum_muR_divisors_eq_zero _ hs]
  simp

theorem integerWeight_zero_of_small_prime (n : ℕ) (hn : 1 < n)
    (hcoag : CoagulationRegion (logVector n n))
    (hsmall : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p^16 < n) : integerWeight n = 0 := by
  have hs := (smallPart_self_gt_one_iff n (by omega)).mpr hsmall
  exact integerWeight_zero_of_smallPart_ne_one n hn hcoag (Nat.ne_of_gt hs)

theorem integerWeight_nonzero_rough_of_coagulation (n : ℕ) (hn : 1 < n)
    (hcoag : CoagulationRegion (logVector n n)) (hweight : integerWeight n ≠ 0) :
    AllPrimeFactorsRough n := by
  apply (smallPart_self_eq_one_iff_rough n (by omega)).mp
  by_contra hs
  exact hweight (integerWeight_zero_of_smallPart_ne_one n hn hcoag hs)

theorem allPrimeFactorsRough_prime (p : ℕ) (hp : p.Prime) : AllPrimeFactorsRough p := by
  intro q hq hqp
  rcases (Nat.dvd_prime hp).mp hqp with hq1 | hqp'
  · exact (hq.ne_one hq1).elim
  · rw [hqp']
    exact Nat.le_pow (by decide : 0 < 16)

theorem actualSource_nonzero_rough (s : Shell) (N n : ℕ)
    (hF : actualSource s N n ≠ 0) : AllPrimeFactorsRough n := by
  have hE := (actualSource_support s N n hF).2.2
  rcases hE with hprime | hcomposite
  · exact allPrimeFactorsRough_prime n hprime.2
  · exact integerWeight_nonzero_rough_of_coagulation n
      (actualSource_nonzero_gt_one s N n hF) hcomposite.1.2.2
      (actualSource_integerWeight_ne_zero s N n hF)

theorem actualSource_nonzero_squarefree (s : Shell) (N n : ℕ)
    (hF : actualSource s N n ≠ 0) : Squarefree n := by
  have hE := (actualSource_support s N n hF).2.2
  rcases hE with hprime | hcomposite
  · exact hprime.2.prime.squarefree
  · exact squarefree_of_rough_of_no_large_square n
      (actualSource_nonzero_rough s N n hF) hcomposite.2

theorem actualSource_nonzero_factor_count (s : Shell) (N n : ℕ)
    (hF : actualSource s N n ≠ 0) : n.primeFactorsList.length ≤ 16 :=
  primeFactorsList_length_le_sixteen_of_rough n (actualSource_nonzero_gt_one s N n hF)
    (actualSource_nonzero_rough s N n hF)

theorem actualSource_nonzero_divisor_card (s : Shell) (N n : ℕ)
    (hF : actualSource s N n ≠ 0) : n.divisors.card ≤ 2^16 := by
  rw [divisors_card_eq_two_pow_of_squarefree n (actualSource_nonzero_squarefree s N n hF)]
  exact Nat.pow_le_pow_right Nat.zero_lt_two (actualSource_nonzero_factor_count s N n hF)

theorem actualSource_integerWeight_abs_le_uniform (s : Shell) (N n : ℕ)
    (hF : actualSource s N n ≠ 0) : |integerWeight n| ≤ (16/5 : ℝ) * 2^16 := by
  have hc : (n.divisors.card : ℝ) ≤ (2 : ℝ)^16 := by
    exact_mod_cast actualSource_nonzero_divisor_card s N n hF
  calc
    _ ≤ (n.divisors.card : ℝ) * (16/5 : ℝ) := integerWeight_abs_le n
    _ ≤ (2 : ℝ)^16 * (16/5 : ℝ) := mul_le_mul_of_nonneg_right hc (by norm_num)
    _ = _ := by ring

theorem actualSource_abs_le_uniform (s : Shell) (N n : ℕ) :
    |actualSource s N n| ≤ Real.log n * ((16/5 : ℝ) * 2^16) := by
  by_cases hF : actualSource s N n = 0
  · rw [hF, abs_zero]
    exact mul_nonneg (Real.log_natCast_nonneg n) (by norm_num)
  · unfold actualSource
    split
    · rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg n)]
      exact mul_le_mul_of_nonneg_left (actualSource_integerWeight_abs_le_uniform s N n hF)
        (Real.log_natCast_nonneg n)
    · simpa using mul_nonneg (Real.log_natCast_nonneg n)
        (show (0 : ℝ) ≤ (16/5) * 2^16 by norm_num)

theorem actualSource_abs_le_uniform_log_target (s : Shell) (N n : ℕ)
    (hn : n ∈ Finset.Ico 1 N) :
    |actualSource s N n| ≤ Real.log N * ((16/5 : ℝ) * 2^16) := by
  obtain ⟨hnpos, hnlt⟩ := Finset.mem_Ico.mp hn
  have hlog : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hnlt.le)
  exact (actualSource_abs_le_uniform s N n).trans
    (mul_le_mul_of_nonneg_right hlog (by norm_num))

theorem integerWeight_nonpos_on_sourceRegion (s : Shell) (N n : ℕ)
    (hE : sourceRegion s N n) (hcomposite : ¬ n.Prime) : integerWeight n ≤ 0 := by
  by_cases hz : integerWeight n = 0
  · simp [hz]
  · have hn := integerWeight_ne_zero_gt_one n hz
    have hparts := sourceRegion_not_prime s N n hE hcomposite
    have hcoag := hparts.1.2.2
    have hrough := integerWeight_nonzero_rough_of_coagulation n hn hcoag hz
    have hsq := squarefree_of_rough_of_no_large_square n hrough hparts.2
    exact integerWeight_nonpos_of_rough_squarefree_weight_sign n hn hrough hsq hcoag
      hcomposite (fun _ hU => weight_sign hU)

theorem actualSource_minorant (s : Shell) (N n : ℕ) :
    actualSource s N n ≤ if shellMem s N n then primeWeight n else 0 :=
  actualSource_minorant_of_composite_sign s N
    (fun m hE hcomp => integerWeight_nonpos_on_sourceRegion s N m hE hcomp) n

theorem actualSource_primePair_le (s : Shell) (N : ℕ) :
    evalFPrimePair (actualSource s) N ≤ primePairMass s N := by
  exact evalFPrimePair_le_primePairMass (actualSource s) s N
    (fun n _ => actualSource_minorant s N n)

end GoldbachChowla
