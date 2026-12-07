import GoldbachChowla.Assembly.EventualClosure
import GoldbachChowla.Analytic.ElementaryAsymptotics
import GoldbachChowla.Analytic.SingularSeriesPositive
import GoldbachChowla.Source.SquareCorrectionCount
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

/-! The rough-partner ledger on the true prime source. It keeps the shell,
unit condition, squareful correction and the weight of the reflected prime. -/

set_option autoImplicit false
noncomputable section
open Finset Filter
open scoped BigOperators ArithmeticFunction.Omega Classical Topology

namespace GoldbachChowla.RoughPartner

def rough (z : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p

def candidates (s : Shell) (N : ℕ) (z : ℝ) : Finset ℕ :=
  (Ico 1 N).filter fun p =>
    shellMem s N p ∧ p.Prime ∧ p.Coprime N ∧ 1 < N - p ∧ rough z (N - p)

def totalMass (s : Shell) (N : ℕ) (z : ℝ) : ℝ :=
  ∑ p ∈ candidates s N z, Real.log p

def rankMass (s : Shell) (N : ℕ) (z : ℝ) (j : ℕ) : ℝ :=
  ∑ p ∈ candidates s N z, if Ω (N - p) = j then Real.log p else 0

def signedMass (s : Shell) (N : ℕ) (z : ℝ) (weight : ℕ → ℝ) : ℝ :=
  ∑ p ∈ candidates s N z, Real.log p * weight (N - p)

def liouvilleR (n : ℕ) : ℝ := (ArithmeticFunction.liouville n : ℤ)

def squarefulCandidates (s : Shell) (N : ℕ) (z : ℝ) : Finset ℕ :=
  (candidates s N z).filter fun p => ¬ Squarefree (N - p)

def squareLoss (s : Shell) (N : ℕ) (z : ℝ) : ℝ :=
  ∑ p ∈ squarefulCandidates s N z, Real.log p

def paperThreshold (N : ℕ) : ℝ := (N : ℝ) ^ (11 / 50 : ℝ)

def massScale (s : Shell) (N : ℕ) : ℝ := mainScale s N / Real.log N

theorem cardFactors_le_four_of_rough {n N : ℕ} {z : ℝ} (hn : 1 < n)
    (hnN : n ≤ N) (hz : 0 < z) (hsize : (N : ℝ) < z ^ 5)
    (hrough : rough z n) : Ω n ≤ 4 := by
  have hlist : ∀ p ∈ n.primeFactorsList, ⌈z⌉₊ ≤ p := by
    intro p hp
    exact Nat.ceil_le.mpr (hrough p (Nat.prime_of_mem_primeFactorsList hp)
      (Nat.dvd_of_mem_primeFactorsList hp))
  have hprod : ⌈z⌉₊ ^ (Ω n) ≤ n := by
    calc
      ⌈z⌉₊ ^ (Ω n) = ⌈z⌉₊ ^ n.primeFactorsList.length := rfl
      _ ≤ n.primeFactorsList.prod := List.pow_length_le_prod _ _ hlist
      _ = n := Nat.prod_primeFactorsList (by omega)
  by_contra! hc
  have hpow := (pow_le_pow_right₀ (Nat.one_le_ceil_iff.mpr hz : 1 ≤ ⌈z⌉₊)
    (show 5 ≤ Ω n by omega)).trans hprod
  have hpow' : (⌈z⌉₊ : ℝ) ^ 5 ≤ n := by exact_mod_cast hpow
  exact (not_lt_of_ge ((pow_le_pow_left₀ hz.le (Nat.le_ceil z) 5).trans
    (hpow'.trans (by exact_mod_cast hnN)))) hsize

theorem paperThreshold_pos {N : ℕ} (hN : 1 < N) : 0 < paperThreshold N :=
  Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _

theorem target_lt_paperThreshold_pow {N : ℕ} (hN : 1 < N) :
    (N : ℝ) < paperThreshold N ^ 5 := by
  rw [paperThreshold, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  exact (Real.rpow_one (N : ℝ)).symm.trans_lt
    (Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hN) (by norm_num))

/-- Ranks one and three account for exactly the odd-parity mass. -/
theorem rank_one_eq_of_liouville (s : Shell) (N : ℕ) {z : ℝ}
    (hz : 0 < z) (hsize : (N : ℝ) < z ^ 5) :
    rankMass s N z 1 =
      (totalMass s N z - signedMass s N z liouvilleR) / 2 - rankMass s N z 3 := by
  have htwice : 2 * (rankMass s N z 1 + rankMass s N z 3) =
      totalMass s N z - signedMass s N z liouvilleR := by
    unfold rankMass totalMass signedMass
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have hn : 1 < N - p := hp'.2.2.2.1
    have hpos := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hn
    have hcap := cardFactors_le_four_of_rough hn (Nat.sub_le _ _) hz hsize hp'.2.2.2.2
    have hrs : Ω (N - p) = 1 ∨ Ω (N - p) = 2 ∨ Ω (N - p) = 3 ∨ Ω (N - p) = 4 := by
      omega
    rw [liouvilleR, ArithmeticFunction.liouville_apply (by omega : N - p ≠ 0)]
    rcases hrs with h | h | h | h <;> rw [h] <;> norm_num <;> ring
  linarith

theorem abs_liouville_sub_moebius_le_squareLoss (s : Shell) (N : ℕ) (z : ℝ) :
    |signedMass s N z liouvilleR - signedMass s N z muR| ≤ squareLoss s N z := by
  unfold signedMass squareLoss squarefulCandidates
  rw [← Finset.sum_sub_distrib, Finset.sum_filter]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro p hp
  have hn : 1 < N - p := (Finset.mem_filter.mp hp).2.2.2.2.1
  have he := ArithmeticFunction.liouville_apply (by omega : N - p ≠ 0)
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg p), liouvilleR, he, muR]
  by_cases h : Squarefree (N - p)
  · simp [h, ArithmeticFunction.moebius_apply_of_squarefree h]
  · simp [h, ArithmeticFunction.moebius_eq_zero_of_not_squarefree h, abs_pow]

/-- The only finite cost in changing the Liouville row to the Möbius row
is the log-weighted mass of squareful reflected partners. -/
theorem rank_one_lower_of_moebius (s : Shell) (N : ℕ) {z : ℝ}
    (hz : 0 < z) (hsize : (N : ℝ) < z ^ 5) :
    (totalMass s N z - signedMass s N z muR - squareLoss s N z) / 2 -
        rankMass s N z 3 ≤ rankMass s N z 1 := by
  rw [rank_one_eq_of_liouville s N hz hsize]
  linarith [(le_abs_self _).trans (abs_liouville_sub_moebius_le_squareLoss s N z)]

/-- Reflect the squareful partners injectively into the existing
square-divisibility union. This pays the replacement on the actual shell. -/
theorem squareLoss_le (s : Shell) (N : ℕ) {z : ℝ} (hz : 0 < z) :
    squareLoss s N z ≤ Real.log N * (2 * (N : ℝ) / z) := by
  have hc : (squarefulCandidates s N z).card ≤ (squareMultipleSet N ⌈z⌉₊).card := by
    refine Finset.card_le_card_of_injOn (fun p => N - p) ?_ ?_
    · intro p hp
      change N - p ∈ squareMultipleSet N ⌈z⌉₊
      obtain ⟨hcan, hnsq⟩ := Finset.mem_filter.mp hp
      have hp' := (Finset.mem_filter.mp hcan).2
      have hn : 1 < N - p := hp'.2.2.2.1
      rw [Nat.squarefree_iff_prime_squarefree] at hnsq
      push Not at hnsq
      obtain ⟨r, hr, hdiv⟩ := hnsq
      have hrd : r ∣ N - p := (dvd_mul_right r r).trans hdiv
      have hrlo := Nat.ceil_le.mpr (hp'.2.2.2.2 r hr hrd)
      have hrhi := (Nat.le_of_dvd (by omega : 0 < N - p) hrd).trans (Nat.sub_le N p)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le N p⟩,
        r, Finset.mem_Icc.mpr ⟨hrlo, hrhi⟩, by simpa only [pow_two] using hdiv⟩
    · intro p hp q hq heq
      change N - p = N - q at heq
      have hpN := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
      have hqN := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2
      omega
  have hceil : 0 < ⌈z⌉₊ := Nat.one_le_ceil_iff.mpr hz
  have hcard : ((squarefulCandidates s N z).card : ℝ) ≤ 2 * (N : ℝ) / z :=
    (show ((squarefulCandidates s N z).card : ℝ) ≤ (squareMultipleSet N ⌈z⌉₊).card by
      exact_mod_cast hc).trans ((squareMultipleSet_card_le N ⌈z⌉₊ hceil).trans
      (div_le_div_of_nonneg_left (by positivity) hz (Nat.le_ceil z)))
  calc
    squareLoss s N z ≤ ∑ _p ∈ squarefulCandidates s N z, Real.log N := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      exact Real.log_le_log (by exact_mod_cast (show 0 < p by omega))
        (by exact_mod_cast hp'.2.le)
    _ = Real.log N * (squarefulCandidates s N z).card := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcard (Real.log_natCast_nonneg N)

/-- The large-square payment is smaller than any fixed fraction of the
paper's unweighted main scale. -/
theorem eventually_squareLoss_le (s : Shell) {error : ℝ} (herror : 0 < error) :
    EventuallyEven (fun N => squareLoss s N (paperThreshold N) ≤ error * massScale s N) := by
  let c := 2 * primeEulerProduct * (s.right - s.left)
  have hc : 0 < c := mul_pos (mul_pos (by norm_num) primeEulerProduct_pos)
    (sub_pos.mpr s.left_lt_right)
  have hsmall : Tendsto (fun N : ℕ => Real.log N ^ 2 / paperThreshold N) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop ((2 : ℕ) : ℝ)
      (by norm_num : (0 : ℝ) < 11 / 50)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, paperThreshold, Real.rpow_natCast] using h
  apply eventuallyEven_of_atTop
  filter_upwards [hsmall.eventually_le_const (show 0 < error * c / 2 by positivity),
    eventually_ge_atTop (2 : ℕ)] with N hdec hN
  have hN' : 1 < N := by omega
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN')
  have hz := paperThreshold_pos hN'
  have hmain : c * N ≤ mainScale s N := by
    unfold c mainScale shellLength
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (singularSeries_ge_base N)
      (mul_nonneg (sub_nonneg.mpr s.left_lt_right.le) (Nat.cast_nonneg N))
  rw [massScale, ← mul_div_assoc, le_div_iff₀ hL]
  calc
    squareLoss s N (paperThreshold N) * Real.log N
      ≤ (Real.log N * (2 * (N : ℝ) / paperThreshold N)) * Real.log N :=
        mul_le_mul_of_nonneg_right (squareLoss_le s N hz) hL.le
    _ = (Real.log N ^ 2 / paperThreshold N) * (2 * N) := by ring
    _ ≤ (error * c / 2) * (2 * N) := mul_le_mul_of_nonneg_right hdec (by positivity)
    _ = error * (c * N) := by ring
    _ ≤ error * mainScale s N := mul_le_mul_of_nonneg_left hmain herror.le

/-- Restore the logarithmic weight of the partner in the paper's shell. -/
theorem log_lower_mul_rank_one_le_pairMass (N : ℕ) (z : ℝ) (hN : 1 < N) :
    (Real.log N - Real.log 2) * rankMass thirdShell N z 1 ≤ primePairMass thirdShell N := by
  let S := (candidates thirdShell N z).filter (fun p => Ω (N - p) = 1)
  let P := (Ico 1 N).filter (fun p =>
    shellMem thirdShell N p ∧ p.Prime ∧ (N - p).Prime)
  have hS : rankMass thirdShell N z 1 = ∑ p ∈ S, Real.log p := by
    simp [rankMass, S, Finset.sum_filter]
  have hsub : S ⊆ P := by
    intro p hp
    obtain ⟨hp, hΩ⟩ := Finset.mem_filter.mp hp
    obtain ⟨hi, hs, hprime, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hi, hs, hprime,
      ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hΩ⟩
  rw [hS, Finset.mul_sum]
  change _ ≤ ∑ p ∈ P, Real.log p * Real.log (N - p : ℕ)
  trans ∑ p ∈ S, Real.log p * Real.log (N - p : ℕ)
  · apply Finset.sum_le_sum
    intro p hp
    have hp' := (Finset.mem_filter.mp (hsub hp)).2
    have hpn := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hsub hp)).1).2.le
    have hpHalf : (p : ℝ) ≤ (1 / 2 : ℝ) * N := hp'.1.2
    have hq : (N : ℝ) / 2 ≤ (N - p : ℕ) := by
      rw [Nat.cast_sub hpn]
      linarith
    have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hl := Real.log_le_log (show 0 < (N : ℝ) / 2 by positivity) hq
    rw [Real.log_div hN'.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hl
    rw [mul_comm (Real.log N - Real.log 2)]
    exact mul_le_mul_of_nonneg_left hl (Real.log_natCast_nonneg p)
  · exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
      mul_nonneg (Real.log_natCast_nonneg p) (Real.log_natCast_nonneg (N - p)))

/-- The three separate estimates imply every fixed weighted prime-pair
margin strictly below half of the remaining budget. The squareful correction
and the partner logarithm are proved internally. -/
theorem eventual_prime_pairs_of_rough_moebius_budget {a b m η : ℝ}
    (hη : 0 < η) (hmargin : 2 * η < a - 2 * b - m)
    (hA : ∀ ε > 0, EventuallyEven (fun N =>
      (a - ε) * massScale thirdShell N ≤ totalMass thirdShell N (paperThreshold N)))
    (hT : ∀ ε > 0, EventuallyEven (fun N =>
      rankMass thirdShell N (paperThreshold N) 3 ≤ (b + ε) * massScale thirdShell N))
    (hM : ∀ ε > 0, EventuallyEven (fun N =>
      signedMass thirdShell N (paperThreshold N) muR ≤ (m + ε) * massScale thirdShell N)) :
    EventuallyEven (fun N => η * mainScale thirdShell N ≤ primePairMass thirdShell N ∧
      Represents N) := by
  let ε := (a - 2 * b - m - 2 * η) / 10
  have hε : 0 < ε := by dsimp [ε]; linarith
  let c := (a - 2 * b - m - 5 * ε) / 2
  have hcη : η < c := by dsimp [c, ε]; linarith
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge := eventuallyEven_of_atTop
    (hlog.eventually_ge_atTop (c * Real.log 2 / (c - η)))
  have hcor := eventually_squareLoss_le thirdShell hε
  apply EventuallyEven.mono
    ((eventuallyEven_ge 2).and (hlarge.and ((hA ε hε).and
      ((hT ε hε).and ((hM ε hε).and hcor)))))
  rintro N ⟨hN, hlargeN, hAN, hTN, hMN, hcorN⟩
  have hN' : 1 < N := by omega
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN')
  have hbase := mainScale_pos thirdShell (by omega : 0 < N)
  have hbudget : c * massScale thirdShell N ≤ rankMass thirdShell N (paperThreshold N) 1 := by
    have h := rank_one_lower_of_moebius thirdShell N (paperThreshold_pos hN')
      (target_lt_paperThreshold_pow hN')
    dsimp [c]
    linarith only [hAN, hTN, hMN, hcorN, h]
  have hmarginN : η * Real.log N ≤ c * (Real.log N - Real.log 2) := by
    have h := (div_le_iff₀ (sub_pos.mpr hcη)).mp hlargeN
    linarith only [h]
  have hlogN : 0 ≤ Real.log N - Real.log 2 := sub_nonneg.mpr
    (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hcount : η * mainScale thirdShell N ≤ primePairMass thirdShell N := calc
    _ = (η * Real.log N) * massScale thirdShell N := by
      unfold massScale
      field_simp
    _ ≤ (c * (Real.log N - Real.log 2)) * massScale thirdShell N :=
      mul_le_mul_of_nonneg_right hmarginN (div_nonneg hbase.le hL.le)
    _ = (Real.log N - Real.log 2) * (c * massScale thirdShell N) := by ring
    _ ≤ (Real.log N - Real.log 2) * rankMass thirdShell N (paperThreshold N) 1 :=
      mul_le_mul_of_nonneg_left hbudget hlogN
    _ ≤ _ := log_lower_mul_rank_one_le_pairMass N _ hN'
  exact ⟨hcount, represents_of_positive_mass thirdShell N ((mul_pos hη hbase).trans_le hcount)⟩

end GoldbachChowla.RoughPartner
