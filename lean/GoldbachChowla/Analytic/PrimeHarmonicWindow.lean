/-
Adapted from sushaan-k/erdos-straus-lean (Apache-2.0).
Exact source hashes and license: third_party/PrimeMertens/PROVENANCE.json.
-/
import GoldbachChowla.Analytic.PrimeMertensSecond

namespace GoldbachChowla.PrimeHarmonic

open Filter Finset Real
open scoped BigOperators Topology

theorem primesUpTo_eq_filter_Icc (N : ℕ) :
    primesUpTo N = (Icc 0 N).filter Nat.Prime := by
  ext p
  simp [primesUpTo, Nat.lt_succ_iff]

theorem primeReciprocalSum_sub {m n : ℕ} (hmn : m ≤ n) :
    (∑ p ∈ (Ioc m n).filter Nat.Prime, (1 : ℝ) / p) =
      primeReciprocalSum n - primeReciprocalSum m := by
  unfold primeReciprocalSum
  rw [primesUpTo_eq_filter_Icc, primesUpTo_eq_filter_Icc]
  simp only [Finset.sum_filter]
  exact sum_Ioc_eq_prefix_sub (fun p : ℕ => if p.Prime then (1 : ℝ) / p else 0) hmn

noncomputable def primeHarmonicWindow (X a b : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Ioc ⌊X ^ a⌋₊ ⌊X ^ b⌋₊).filter Nat.Prime, (1 : ℝ) / p

/-- For `0 < a < b`, `∑_{X^a < p ≤ X^b} 1/p = log(b/a) + O(1/log X)` (Lemma 3.1). -/
theorem prime_reciprocal_window {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C X₀ : ℝ, 0 < C ∧ ∀ X : ℝ, X₀ ≤ X →
      |(∑ p ∈ (Finset.Ioc ⌊X ^ a⌋₊ ⌊X ^ b⌋₊).filter Nat.Prime,
          (1 : ℝ) / p) - log (b / a)| ≤ C / log X := by
  obtain ⟨C, hC, h⟩ := mertensSecond
  have hb : 0 < b := ha.trans hab
  refine ⟨C * (1 / a + 1 / b), exp (max 1 (log 2 / a)), by positivity, ?_⟩
  intro X hX
  have hXp : 0 < X := (exp_pos _).trans_le hX
  have hlog : max 1 (log 2 / a) ≤ log X := (Real.le_log_iff_exp_le hXp).mpr hX
  have hlog1 : 1 ≤ log X := (le_max_left _ _).trans hlog
  have hlogp : 0 < log X := zero_lt_one.trans_le hlog1
  have hX1 : 1 ≤ X := (Real.log_nonneg_iff hXp).mp hlogp.le
  have hpowap : 0 < X ^ a := rpow_pos_of_pos hXp _
  have hpowbp : 0 < X ^ b := rpow_pos_of_pos hXp _
  have hpow2 : (2 : ℝ) ≤ X ^ a := by
    apply (log_le_log_iff (by norm_num) hpowap).mp
    rw [log_rpow hXp]
    have hh := (le_max_right 1 (log 2 / a)).trans hlog
    simpa only [mul_comm] using (div_le_iff₀ ha).mp hh
  have hpowers : X ^ a ≤ X ^ b := rpow_le_rpow_of_exponent_le hX1 hab.le
  have hpowerb2 := hpow2.trans hpowers
  have hw : (∑ p ∈ (Finset.Ioc ⌊X ^ a⌋₊ ⌊X ^ b⌋₊).filter Nat.Prime,
      (1 : ℝ) / p) = primeReciprocalSum ⌊X ^ b⌋₊ - primeReciprocalSum ⌊X ^ a⌋₊ := by
    exact primeReciprocalSum_sub (Nat.floor_mono hpowers)
  have hlogdiff : log (log (X ^ b)) - log (log (X ^ a)) = log (b / a) := by
    rw [log_rpow hXp, log_rpow hXp, log_mul hb.ne' hlogp.ne',
      log_mul ha.ne' hlogp.ne', log_div hb.ne' ha.ne']
    ring
  have heq : primeReciprocalSum ⌊X ^ b⌋₊ - primeReciprocalSum ⌊X ^ a⌋₊ - log (b / a) =
      (primeReciprocalSum ⌊X ^ b⌋₊ - (log (log (X ^ b)) + mertensSecondConstant)) -
        (primeReciprocalSum ⌊X ^ a⌋₊ - (log (log (X ^ a)) + mertensSecondConstant)) := by
    rw [← hlogdiff]
    ring
  rw [hw, heq]
  calc
    _ ≤ |primeReciprocalSum ⌊X ^ b⌋₊ - (log (log (X ^ b)) + mertensSecondConstant)| +
        |primeReciprocalSum ⌊X ^ a⌋₊ - (log (log (X ^ a)) + mertensSecondConstant)| := abs_sub _ _
    _ ≤ C / log (X ^ b) + C / log (X ^ a) := add_le_add (h _ hpowerb2) (h _ hpow2)
    _ = (C * (1 / a + 1 / b)) / log X := by
      rw [log_rpow hXp, log_rpow hXp]
      field_simp
      ring

theorem mem_primeHarmonicWindow_iff {X a b : ℝ} {p : ℕ} (hX : 1 < X) :
    p ∈ (Finset.Ioc ⌊X ^ a⌋₊ ⌊X ^ b⌋₊).filter Nat.Prime ↔
      p.Prime ∧ a < Real.log p / Real.log X ∧ Real.log p / Real.log X ≤ b := by
  have hXp : 0 < X := zero_lt_one.trans hX
  have hlX : 0 < Real.log X := Real.log_pos hX
  by_cases hp : p.Prime
  · have hpp : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hlo : ⌊X ^ a⌋₊ < p ↔ a < Real.log p / Real.log X := by
      rw [Nat.floor_lt (Real.rpow_pos_of_pos hXp a).le,
        Real.rpow_lt_iff_lt_log hXp hpp, lt_div_iff₀ hlX]
    have hhi : p ≤ ⌊X ^ b⌋₊ ↔ Real.log p / Real.log X ≤ b := by
      rw [Nat.le_floor_iff (Real.rpow_pos_of_pos hXp b).le,
        Real.le_rpow_iff_log_le hpp hXp, div_le_iff₀ hlX]
    simp only [Finset.mem_filter, Finset.mem_Ioc, hp, and_true, true_and, hlo, hhi]
  · simp only [Finset.mem_filter, hp, and_false, false_and]

theorem primeHarmonicWindow_tendsto {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun X : ℝ => primeHarmonicWindow X a b) atTop (𝓝 (log (b / a))) := by
  obtain ⟨C, X₀, hC, hbound⟩ := prime_reciprocal_window ha hab
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  have hzero : Tendsto (fun X : ℝ => C / log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  refine squeeze_zero' (Eventually.of_forall fun X => abs_nonneg _) ?_ hzero
  filter_upwards [eventually_ge_atTop X₀] with X hX
  exact hbound X hX

theorem primeHarmonicWindow_nat_tendsto {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun N : ℕ => primeHarmonicWindow N a b) atTop (𝓝 (log (b / a))) :=
  (primeHarmonicWindow_tendsto ha hab).comp tendsto_natCast_atTop_atTop

end GoldbachChowla.PrimeHarmonic
