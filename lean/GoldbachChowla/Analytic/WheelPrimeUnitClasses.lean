import GoldbachChowla.Analytic.WheelBonferroniBudget
import GoldbachChowla.Analytic.ElementaryAsymptotics

/-! The actual shell primes exceed every wheel prime eventually. Hence
nonunit target classes contribute exactly zero to the finite wheel expansion,
before any prime-distribution estimate is applied. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open Filter Topology

namespace GoldbachChowla

theorem eventually_wheelLimit_le_shell_left (s : Shell) (a : ℕ) :
    ∀ᶠ N : ℕ in atTop, wheelLimit a N ≤ s.left*N := by
  have hsqrt : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp
        tendsto_natCast_atTop_atTop
  filter_upwards [eventually_log_pow_le_sqrt a,
    hsqrt.eventually_ge_atTop (1/s.left)] with N hlog hs
  have h1 : 1 ≤ s.left*Real.sqrt N := by
    have h := (div_le_iff₀ s.left_pos).mp hs
    simpa only [mul_comm] using h
  calc
    _ ≤ Real.sqrt N := hlog
    _ = Real.sqrt N*1 := by ring
    _ ≤ Real.sqrt N*(s.left*Real.sqrt N) :=
      mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ = s.left*(Real.sqrt N*Real.sqrt N) := by ring
    _ = s.left*N := by rw [Real.mul_self_sqrt (Nat.cast_nonneg N)]

theorem wheelPrimeProgressionCount_zero_nonunit (s : Shell) (a N d : ℕ)
    (hd : d ∣ wheelModulus a N) (hcop : ¬d.Coprime N)
    (hsmall : (⌊wheelLimit a N⌋₊ : ℝ) ≤ s.left*N) :
    wheelPrimeProgressionCount s N d = 0 := by
  unfold wheelPrimeProgressionCount
  apply Finset.sum_eq_zero
  intro p hp
  have hpprime := (Finset.mem_filter.mp hp).2
  have hpN : p ≤ N := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2.le
  have hno : ¬(shellMem s N p ∧ Nat.ModEq d p N) := by
    rintro ⟨hshell,hmod⟩
    obtain ⟨q,hq,hqd,hqN⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    have hdiff : q ∣ N-p := hqd.trans ((Nat.modEq_iff_dvd' hpN).mp hmod)
    have hqp : q ∣ p := (Nat.dvd_add_iff_left hdiff).mpr
      (by simpa only [Nat.sub_add_cancel hpN, Nat.add_sub_of_le hpN] using hqN)
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hpprime).mp hqp
    have hqw : q ∈ (wheelModulus a N).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq,hqd.trans hd,(wheelModulus_pos a N).ne'⟩
    rw [wheelModulus_primeFactors] at hqw
    have hql : q ≤ ⌊wheelLimit a N⌋₊ :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hqw).1).2
    have hpr : (p : ℝ) ≤ ⌊wheelLimit a N⌋₊ := by exact_mod_cast (heq ▸ hql)
    linarith [hshell.1]
  exact if_neg hno

theorem eventually_wheelPrimeProgressionCount_zero_nonunit (s : Shell) (a : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ,
      d ∣ wheelModulus a N → ¬d.Coprime N → wheelPrimeProgressionCount s N d = 0 := by
  filter_upwards [eventually_wheelLimit_le_shell_left s a] with N hN
  intro d hd hc
  exact wheelPrimeProgressionCount_zero_nonunit s a N d hd hc
    ((Nat.floor_le (pow_nonneg (Real.log_natCast_nonneg N) a)).trans hN)

theorem eventually_wheelTruncatedBudget_eq_unit_progressions (s : Shell) (a : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, wheelTruncatedBudget s a N r =
      wheelMultiplier a N * ∑ d ∈ (wheelModulus a N).divisors,
        if d.Coprime N ∧ ArithmeticFunction.cardDistinctFactors d ≤ r then
          muR d*wheelPrimeProgressionCount s N d else 0 := by
  filter_upwards [eventually_wheelPrimeProgressionCount_zero_nonunit s a] with N hN
  intro r
  rw [wheelTruncatedBudget_eq_progressions]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hc : d.Coprime N
  · by_cases hr : ArithmeticFunction.cardDistinctFactors d ≤ r
    · rw [if_pos hr, if_pos ⟨hc,hr⟩]
    · rw [if_neg hr, if_neg (fun h => hr h.2)]
  · have hz := hN d (Nat.dvd_of_mem_divisors hd) hc
    by_cases hr : ArithmeticFunction.cardDistinctFactors d ≤ r
    · rw [if_pos hr, if_neg (fun h => hc h.1), hz, mul_zero]
    · rw [if_neg hr, if_neg (fun h => hc h.1)]

end GoldbachChowla
