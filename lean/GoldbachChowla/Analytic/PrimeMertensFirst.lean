/-
Adapted from sushaan-k/erdos-straus-lean (Apache-2.0).
Exact source hashes and license: third_party/PrimeMertens/PROVENANCE.json.
Only the elementary prime Mertens proof closure is used.
-/
import GoldbachChowla.Analytic.PrimeHarmonicArithmetic
import Mathlib.Analysis.PSeries

namespace GoldbachChowla.PrimeHarmonic

open Finset Real
open scoped BigOperators ArithmeticFunction Nat

/-- `log n! = ∑_{m ≤ n} log m`. -/
theorem log_factorial_eq_sum_log (n : ℕ) :
    log (n ! : ℝ) = ∑ m ∈ Icc 1 n, log (m : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), ih,
      Finset.sum_Icc_succ_top (by omega)]
    ring

/-- Legendre's identity `log n! = ∑_{d ≤ n} Λ(d) ⌊n/d⌋`. -/
theorem log_factorial_eq (n : ℕ) :
    log (n ! : ℝ) = ∑ d ∈ Icc 1 n, Λ d * ((n / d : ℕ) : ℝ) := by
  rw [log_factorial_eq_sum_log]
  have hdiv : ∀ m ∈ Icc 1 n, log (m : ℝ) = ∑ d ∈ m.divisors, Λ d := fun m _ =>
    ArithmeticFunction.vonMangoldt_sum.symm
  rw [Finset.sum_congr rfl hdiv,
    Finset.sum_comm' (t' := Icc 1 n) (s' := fun d => (Icc 1 n).filter (fun m => d ∣ m))]
  · apply Finset.sum_congr rfl
    intro d _
    have hIcc : Icc 1 n = Ioc 0 n := Finset.Icc_add_one_left_eq_Ioc 0 n
    rw [sum_const, nsmul_eq_mul, hIcc, Nat.Ioc_filter_dvd_card_eq_div, mul_comm]
  · intro m d
    simp only [mem_Icc, Nat.mem_divisors, mem_filter]
    constructor
    · rintro ⟨⟨h1, hm⟩, hdm, -⟩
      exact ⟨⟨⟨h1, hm⟩, hdm⟩, Nat.pos_of_dvd_of_pos hdm h1, (Nat.le_of_dvd h1 hdm).trans hm⟩
    · rintro ⟨⟨⟨h1, hm⟩, hdm⟩, -, -⟩
      exact ⟨⟨h1, hm⟩, hdm, by omega⟩

/-- `⌊n/d⌋ ≤ n/d ≤ ⌊n/d⌋ + 1`. -/
theorem natDiv_le_div_le (n d : ℕ) (hd : 0 < d) :
    ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d ∧ (n : ℝ) / d ≤ ((n / d : ℕ) : ℝ) + 1 := by
  refine ⟨Nat.cast_div_le, ?_⟩
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hdr]
  have h3 : (n : ℝ) = d * (n / d : ℕ) + (n % d : ℕ) := by exact_mod_cast (Nat.div_add_mod n d).symm
  have h4 : ((n % d : ℕ) : ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt n hd).le
  nlinarith

/-- `0 ≤ n ∑_{d ≤ n} Λ(d)/d - log n! ≤ ψ(n)`. -/
theorem legendre_bounds (n : ℕ) :
    0 ≤ n * ∑ d ∈ Icc 1 n, Λ d / d - log (n ! : ℝ) ∧
      n * ∑ d ∈ Icc 1 n, Λ d / d - log (n ! : ℝ) ≤ psi n := by
  have heq : (n : ℝ) * ∑ d ∈ Icc 1 n, Λ d / d - log (n ! : ℝ) =
      ∑ d ∈ Icc 1 n, Λ d * ((n : ℝ) / d - ((n / d : ℕ) : ℝ)) := by
    rw [log_factorial_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [heq]
  constructor
  · apply Finset.sum_nonneg
    intro d hd
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (sub_nonneg.mpr (natDiv_le_div_le n d (mem_Icc.mp hd).1).1)
  · rw [psi, Nat.floor_natCast]
    apply Finset.sum_le_sum
    intro d hd
    have h := natDiv_le_div_le n d (mem_Icc.mp hd).1
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (by linarith)

/-- `log n! = n log n + O(n)`. -/
theorem log_factorial_bounds (n : ℕ) :
    n * log n - n ≤ log (n ! : ℝ) ∧ log (n ! : ℝ) ≤ n * log n := by
  have hfpos : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  constructor
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have h := Real.pow_div_factorial_le_exp (n : ℝ) hnpos.le n
      have hl := Real.log_le_log (by positivity) h
      rw [Real.log_exp, Real.log_div (by positivity) hfpos.ne', Real.log_pow] at hl
      linarith
  · rw [← Real.log_pow]
    exact Real.log_le_log hfpos (by exact_mod_cast Nat.factorial_le_pow n)

/-- The proper prime powers `p ^ k ≤ N`, `k ≥ 2`, weighted by `log p / p ^ k`. -/
noncomputable def primePowerTail (N : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo N, ∑ k ∈ Icc 2 (Nat.log p N), log p / (p : ℝ) ^ k

/-- `∑_{d ≤ N} Λ(d)/d` splits into the primes and the proper prime powers. -/
theorem sum_vonMangoldt_div_eq (N : ℕ) :
    ∑ d ∈ Icc 1 N, Λ d / d = (∑ p ∈ primesUpTo N, log p / p) + primePowerTail N := by
  have h := sum_vonMangoldt_mul N (fun d => 1 / (d : ℝ))
  simp only [mul_one_div] at h
  rw [h, primePowerTail, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hpp, hpN⟩ := mem_primesUpTo.mp hp
  have hL : 1 ≤ Nat.log p N := Nat.log_pos hpp.one_lt hpN
  rw [← Finset.insert_Icc_add_one_left_eq_Icc hL, Finset.sum_insert (by simp), mul_add,
    Finset.mul_sum]
  push_cast
  simp only [pow_one, mul_one_div]

/-- `log n / (n (n - 1)) ≥ 0`. -/
theorem primePowerWeight_nonneg (n : ℕ) :
    0 ≤ log (n : ℝ) / (n * ((n : ℝ) - 1)) := by
  apply div_nonneg (Real.log_natCast_nonneg n)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

/-- `log n / (n (n - 1)) ≤ 4 n^{-3/2}`. -/
theorem primePowerWeight_le (n : ℕ) :
    log (n : ℝ) / (n * ((n : ℝ) - 1)) ≤ 4 * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) := by
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < n := by linarith
    have hlog := Real.log_le_rpow_div hpos.le (by norm_num : (0 : ℝ) < 1 / 2)
    have hnn : (n : ℝ) * n = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add hpos]; norm_num; ring
    have h32 : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hpos _
    have h12 : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hpos _
    rw [div_le_iff₀ (by nlinarith)]
    calc
      log (n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) := hlog
      _ = 4 * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) * (n * n / 2) := by
        rw [hnn]; field_simp; ring
      _ ≤ 4 * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) * (n * ((n : ℝ) - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith

/-- `∑_{n ≥ 2} log n / (n (n - 1)) < ∞`. -/
theorem summable_primePowerWeight :
    Summable fun n : ℕ => log (n : ℝ) / (n * ((n : ℝ) - 1)) :=
  Summable.of_nonneg_of_le primePowerWeight_nonneg primePowerWeight_le
    ((Real.summable_one_div_nat_rpow.mpr (by norm_num)).mul_left 4)

/-- The proper prime powers contribute a bounded amount:
`∑_p ∑_{j ≥ 2} log p / p ^ j ≤ ∑_{n ≥ 2} log n / (n (n - 1))`. -/
theorem primePowerTail_bounds (N : ℕ) :
    0 ≤ primePowerTail N ∧
      primePowerTail N ≤ ∑' n : ℕ, log (n : ℝ) / (n * ((n : ℝ) - 1)) := by
  constructor
  · apply Finset.sum_nonneg
    intro p _
    apply Finset.sum_nonneg
    intro k _
    exact div_nonneg (Real.log_natCast_nonneg p) (by positivity)
  · calc
      primePowerTail N ≤ ∑ p ∈ primesUpTo N, log (p : ℝ) / (p * ((p : ℝ) - 1)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpp := (mem_primesUpTo.mp hp).1
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
        have hlogp : 0 ≤ log (p : ℝ) := Real.log_natCast_nonneg p
        have hset : Icc 2 (Nat.log p N) = Ico 2 (Nat.log p N + 1) := by
          ext k; simp only [mem_Icc, mem_Ico]; omega
        have hgeom : ∑ k ∈ Icc 2 (Nat.log p N), (1 / (p : ℝ)) ^ k ≤
            (1 / (p : ℝ)) ^ 2 / (1 - 1 / p) := by
          rw [hset]
          have hx : (0 : ℝ) ≤ 1 / p := by positivity
          have h'x : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          rcases le_or_gt 2 (Nat.log p N + 1) with hmn | hmn
          · rw [geom_sum_Ico' h'x.ne hmn]
            apply div_le_div₀ (pow_nonneg hx _) _ (sub_pos.2 h'x) le_rfl
            exact sub_le_self _ (pow_nonneg hx _)
          · rw [Ico_eq_empty (by omega), sum_empty]
            exact div_nonneg (pow_nonneg hx _) (sub_nonneg.2 h'x.le)
        have hval : (1 / (p : ℝ)) ^ 2 / (1 - 1 / p) = 1 / (p * ((p : ℝ) - 1)) := by
          have hp0 : (p : ℝ) ≠ 0 := by linarith
          have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
          field_simp
        calc
          ∑ k ∈ Icc 2 (Nat.log p N), log (p : ℝ) / (p : ℝ) ^ k =
              log (p : ℝ) * ∑ k ∈ Icc 2 (Nat.log p N), (1 / (p : ℝ)) ^ k := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            rw [one_div_pow, mul_one_div]
          _ ≤ log (p : ℝ) * (1 / (p * ((p : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left (hgeom.trans hval.le) hlogp
          _ = log (p : ℝ) / (p * ((p : ℝ) - 1)) := mul_one_div _ _
      _ ≤ ∑' n : ℕ, log (n : ℝ) / (n * ((n : ℝ) - 1)) :=
        summable_primePowerWeight.sum_le_tsum _ (fun n _ => primePowerWeight_nonneg n)

/-- Mertens' first theorem at integers: `∑_{p ≤ n} log p / p = log n + O(1)`. -/
theorem mertensFirst_nat :
    ∃ C > 0, ∀ n : ℕ, |(∑ p ∈ primesUpTo n, log p / p) - log n| ≤ C := by
  set D := ∑' n : ℕ, log (n : ℝ) / (n * ((n : ℝ) - 1))
  have hD0 : 0 ≤ D := tsum_nonneg primePowerWeight_nonneg
  have hlog4 : 0 < log (4 : ℝ) := log_pos (by norm_num)
  refine ⟨log 4 + 5 + D, by linarith, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [primesUpTo_eq_empty_of_le_one (by norm_num)]
    simp only [sum_empty, Nat.cast_zero, log_zero, sub_zero, abs_zero]
    linarith
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hL0, hL1⟩ := legendre_bounds n
  obtain ⟨hF0, hF1⟩ := log_factorial_bounds n
  have hpsi := psi_le hnr.le
  have hsplit := sum_vonMangoldt_div_eq n
  obtain ⟨hT0, hT1⟩ := primePowerTail_bounds n
  set S := ∑ d ∈ Icc 1 n, Λ d / d
  set B := ∑ p ∈ primesUpTo n, log (p : ℝ) / p
  have hS_lo : log n - 1 ≤ S := by
    have h : (n : ℝ) * (log n - 1) ≤ n * S := by nlinarith
    exact le_of_mul_le_mul_left h hnr
  have hS_hi : S ≤ log n + (log 4 + 4) := by
    have h : (n : ℝ) * S ≤ n * (log n + (log 4 + 4)) := by nlinarith
    exact le_of_mul_le_mul_left h hnr
  rw [abs_le]
  constructor <;> linarith


end GoldbachChowla.PrimeHarmonic
