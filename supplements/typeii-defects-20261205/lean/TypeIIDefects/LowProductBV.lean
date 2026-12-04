import TypeIIDefects.LowProductAggregation
import GoldbachChowla.Analytic.ActualSourcePrefixBV
import GoldbachChowla.Analytic.FiniteAbel
import GoldbachChowla.Analytic.GYUniform

/-!
# Actual-source weighted progression bridge for the low-product strip

The bounds below are derived from the old actual full-prefix discrepancy.
The weight is the genuine reciprocal logarithm on a literal finite range.
They do not assume the final low-product payout or any reflected cancellation.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.TypeIIDefects

/-- The increasing-weight version of the existing finite Abel estimate. -/
theorem abs_sum_Icc_mul_le_two_endpoint (a w : ℕ → ℝ) (Y : ℕ) (E : ℝ)
    (hY : 0 < Y) (hE : 0 ≤ E)
    (hpref : ∀ y ≤ Y, |∑ n ∈ Finset.Icc 1 y, a n| ≤ E)
    (hw0 : ∀ n, 0 ≤ w n) (hw : MonotoneOn w (Set.Icc 1 Y)) :
    |∑ n ∈ Finset.Icc 1 Y, a n * w n| ≤ 2 * E * w Y := by
  let g : ℕ → ℝ := fun n => max 0 (w Y - w n)
  have hg0 : ∀ n, 0 ≤ g n := fun n => le_max_left _ _
  have hg : AntitoneOn g (Set.Icc 1 Y) := by
    intro n hn m hm hnm
    exact max_le_max le_rfl (sub_le_sub_left (hw hn hm hnm) (w Y))
  have hweight : ∀ n ∈ Finset.Icc 1 Y, g n = w Y - w n := by
    intro n hn
    have hn' := Finset.mem_Icc.mp hn
    have hle : w n ≤ w Y := hw hn' ⟨by omega, le_rfl⟩ hn'.2
    exact max_eq_right (sub_nonneg.mpr hle)
  have hsplit : (∑ n ∈ Finset.Icc 1 Y, a n * w n) =
      w Y * (∑ n ∈ Finset.Icc 1 Y, a n) -
        ∑ n ∈ Finset.Icc 1 Y, a n * g n := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    rw [hweight n hn]
    ring
  have hAbel := abs_sum_Icc_mul_le_of_abs_prefix_le a g Y E hpref hg0 hg
  have hg1 : g 1 ≤ w Y := max_le (hw0 Y) (sub_le_self _ (hw0 1))
  rw [hsplit]
  calc
    _ ≤ |w Y * ∑ n ∈ Finset.Icc 1 Y, a n| +
        |∑ n ∈ Finset.Icc 1 Y, a n * g n| := abs_sub _ _
    _ ≤ w Y * E + E * g 1 := by
      apply add_le_add _ hAbel
      rw [abs_mul, abs_of_nonneg (hw0 Y)]
      exact mul_le_mul_of_nonneg_left (hpref Y le_rfl) (hw0 Y)
    _ ≤ w Y * E + E * w Y :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hg1 hE)
    _ = _ := by ring

def actualWeightedProgression (s : Shell) (N q Y : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 Y).filter (fun n => q ∣ N - n), actualSource s N n * w n

def actualWeightedProgressionCenter (s : Shell) (N q Y : ℕ) (w : ℕ → ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 Y, actualSource s N n * w n) / (q.totient : ℝ)

theorem actualWeightedProgression_error_le (s : Shell) (N q Y : ℕ) (w : ℕ → ℝ)
    (hY : 0 < Y) (hYN : Y ≤ N) (hw0 : ∀ n, 0 ≤ w n)
    (hw : MonotoneOn w (Set.Icc 1 Y)) :
    |actualWeightedProgression s N q Y w - actualWeightedProgressionCenter s N q Y w| ≤
      2 * fullSourcePrefixMaxError (actualSource s) N q * w Y := by
  let a : ℕ → ℝ := fun n =>
    (if q ∣ N - n then actualSource s N n else 0) -
      actualSource s N n / (q.totient : ℝ)
  have hpref : ∀ y ≤ Y, |∑ n ∈ Finset.Icc 1 y, a n| ≤
      fullSourcePrefixMaxError (actualSource s) N q := by
    intro y hy
    have heq : (∑ n ∈ Finset.Icc 1 y, a n) =
        fullSourcePrefixDiscrepancy (actualSource s) N q y := by
      unfold fullSourcePrefixDiscrepancy fullSourceProgressionPrefix
      dsimp only [a]
      simp only [div_eq_mul_inv, Finset.sum_sub_distrib, Finset.sum_mul,
        Finset.sum_filter]
    rw [heq]
    exact abs_fullSourcePrefixDiscrepancy_le_max (actualSource s) N q y (hy.trans hYN)
  have hsplit : actualWeightedProgression s N q Y w -
      actualWeightedProgressionCenter s N q Y w =
        ∑ n ∈ Finset.Icc 1 Y, a n * w n := by
    unfold actualWeightedProgression actualWeightedProgressionCenter
    simp only [Finset.sum_filter, div_eq_mul_inv, Finset.sum_mul]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    dsimp only [a]
    by_cases hdiv : q ∣ N - n <;> simp [hdiv] <;> ring
  rw [hsplit]
  exact abs_sum_Icc_mul_le_two_endpoint a w Y _ hY
    (fullSourcePrefixMaxError_nonneg _ _ _) hpref hw0 hw

/-- A total real weight agreeing with the genuine reciprocal logarithm on
every positive-log point. The positive part only guards irrelevant endpoints. -/
def lowProductLogWeight (N p n : ℕ) : ℝ :=
  max 0 (1 / Real.log (((N - n : ℕ) : ℝ) / (p : ℝ)))

theorem lowProductLogWeight_nonneg (N p n : ℕ) : 0 ≤ lowProductLogWeight N p n :=
  le_max_left _ _

theorem lowProductLogWeight_log_lower (N p n : ℕ)
    (hp : 0 < p) (hpn : 2 * p ≤ N - n) :
    Real.log (2 : ℝ) ≤ Real.log (((N - n : ℕ) : ℝ) / (p : ℝ)) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  apply Real.log_le_log (by norm_num)
  apply (le_div_iff₀ hpR).mpr
  exact_mod_cast hpn

theorem lowProductLogWeight_le (N p n : ℕ)
    (hp : 0 < p) (hpn : 2 * p ≤ N - n) :
    lowProductLogWeight N p n ≤ 1 / Real.log (2 : ℝ) := by
  have htwo : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog := lowProductLogWeight_log_lower N p n hp hpn
  have hlogpos := lt_of_lt_of_le htwo hlog
  unfold lowProductLogWeight
  rw [max_eq_right (div_nonneg (by norm_num) hlogpos.le)]
  exact div_le_div_of_nonneg_left (by norm_num) htwo hlog

theorem lowProductLogWeight_monotone (N p : ℕ)
    (hp : 0 < p) (hpN : 2 * p < N) :
    MonotoneOn (lowProductLogWeight N p) (Set.Icc 1 (N - 2 * p)) := by
  intro n hn m hm hnm
  have hnY : n ≤ N - 2 * p := hn.2
  have hmY : m ≤ N - 2 * p := hm.2
  have hpn : 2 * p ≤ N - n := by omega
  have hpm : 2 * p ≤ N - m := by omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have htwo : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hln := lt_of_lt_of_le htwo (lowProductLogWeight_log_lower N p n hp hpn)
  have hlm := lt_of_lt_of_le htwo (lowProductLogWeight_log_lower N p m hp hpm)
  have hdiff : N - m ≤ N - n := by omega
  have hlog : Real.log (((N - m : ℕ) : ℝ) / (p : ℝ)) ≤
      Real.log (((N - n : ℕ) : ℝ) / (p : ℝ)) := by
    apply Real.log_le_log
    · exact div_pos (by exact_mod_cast (show 0 < N - m by omega)) hpR
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hdiff) hpR.le
  unfold lowProductLogWeight
  rw [max_eq_right (div_nonneg (by norm_num) hln.le),
    max_eq_right (div_nonneg (by norm_num) hlm.le)]
  exact div_le_div_of_nonneg_left (by norm_num) hlm hlog

/-- A literal actual-source progression estimate from the already proved
full-prefix maximum. Its finite center is retained, not replaced by a density. -/
theorem actualLogProgression_error_le (s : Shell) (N q p : ℕ)
    (hp : 0 < p) (hpN : 2 * p < N) :
    |actualWeightedProgression s N q (N - 2 * p) (lowProductLogWeight N p) -
      actualWeightedProgressionCenter s N q (N - 2 * p) (lowProductLogWeight N p)| ≤
      (2 / Real.log (2 : ℝ)) * fullSourcePrefixMaxError (actualSource s) N q := by
  have hY : 0 < N - 2 * p := Nat.sub_pos_iff_lt.mpr hpN
  have hb := actualWeightedProgression_error_le s N q (N - 2 * p)
    (lowProductLogWeight N p) hY (Nat.sub_le _ _)
    (lowProductLogWeight_nonneg N p) (lowProductLogWeight_monotone N p hp hpN)
  have hpY : 2 * p ≤ N - (N - 2 * p) := by omega
  have hw := lowProductLogWeight_le N p (N - 2 * p) hp hpY
  calc
    _ ≤ _ := hb
    _ ≤ (2 * fullSourcePrefixMaxError (actualSource s) N q) / Real.log (2 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hw
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
          (fullSourcePrefixMaxError_nonneg (actualSource s) N q))
      simpa only [mul_one_div] using h
    _ = _ := by ring

theorem sum_hyperbola_eq_divisor_count (Q : ℕ) (E : ℕ → ℝ) :
    (∑ p ∈ Finset.Icc 1 Q, ∑ r ∈ Finset.Icc 1 (Q / p), E (p * r)) =
      ∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) * E q := by
  rw [← sum_Icc_divisors_eq_hyperbola]
  apply Finset.sum_congr rfl
  intro q hq
  calc
    _ = ∑ _p ∈ q.divisors, E q := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hp)]
    _ = _ := by simp

theorem product_error_sum_le_divisor_sum (Q R : ℕ) (ps : Finset ℕ) (E : ℕ → ℝ)
    (hE : ∀ q, 0 ≤ E q) (hps : ps ⊆ Finset.Icc 1 Q)
    (hPR : ∀ p ∈ ps, p * R ≤ Q) :
    (∑ p ∈ ps, ∑ r ∈ Finset.Icc 1 R, E (p * r)) ≤
      ∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) * E q := by
  calc
    _ ≤ ∑ p ∈ ps, ∑ r ∈ Finset.Icc 1 (Q / p), E (p * r) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpPos : 0 < p := (Finset.mem_Icc.mp (hps hp)).1
      have hR : R ≤ Q / p := (Nat.le_div_iff_mul_le hpPos).mpr (by
        simpa [Nat.mul_comm] using hPR p hp)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro r hr
        obtain ⟨hr1, hrR⟩ := Finset.mem_Icc.mp hr
        exact Finset.mem_Icc.mpr ⟨hr1, hrR.trans hR⟩
      · intro r hr hnot
        exact hE _
    _ ≤ ∑ p ∈ Finset.Icc 1 Q, ∑ r ∈ Finset.Icc 1 (Q / p), E (p * r) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hps
      intro p hp hnot
      exact Finset.sum_nonneg (fun r hr => hE _)
    _ = _ := sum_hyperbola_eq_divisor_count Q E

/-- The actual low-strip progression error, with its exact finite full-source
center subtracted and with nonunit moduli excluded before taking that center. -/
def actualLowProgressionDefectSum (s : Shell) (N U V R : ℕ) (ps : Finset ℕ) : ℝ :=
  ∑ p ∈ ps, (Real.log (p : ℝ) / Real.log (N : ℝ)) *
    ∑ r ∈ Finset.Icc 1 R, if (p * r).Coprime N then lowProductCoefficient U V r *
      (actualWeightedProgression s N (p * r) (N - 2 * p) (lowProductLogWeight N p) -
        actualWeightedProgressionCenter s N (p * r) (N - 2 * p) (lowProductLogWeight N p))
      else 0

/-- Actual, finite BV error transfer after multiplication of the two arithmetic
factors. Product multiplicity is paid by the already available divisor weight. -/
theorem actualLowProgressionDefectSum_abs_le (s : Shell) (N U V R Q : ℕ)
    (ps : Finset ℕ) (hN : 1 < N) (hQN : Q ≤ N)
    (hps : ps ⊆ Finset.Icc 1 Q) (hPR : ∀ p ∈ ps, p * R ≤ Q)
    (hpN : ∀ p ∈ ps, 2 * p < N) :
    |actualLowProgressionDefectSum s N U V R ps| ≤
      (2 / Real.log (2 : ℝ)) * Real.log (N : ℝ) *
        ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => q.Coprime N),
          (q.divisors.card : ℝ) * fullSourcePrefixMaxError (actualSource s) N q := by
  let E : ℕ → ℝ := unitFullSourcePrefixMaxError (actualSource s) N
  have hE : ∀ q, 0 ≤ E q := unitFullSourcePrefixMaxError_nonneg (actualSource s) N
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have htwo : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hC : 0 ≤ (2 / Real.log (2 : ℝ)) * Real.log (N : ℝ) := by positivity
  have hterm : ∀ p ∈ ps, ∀ r ∈ Finset.Icc 1 R,
      |(Real.log (p : ℝ) / Real.log (N : ℝ)) *
        (if (p * r).Coprime N then lowProductCoefficient U V r *
          (actualWeightedProgression s N (p * r) (N - 2 * p) (lowProductLogWeight N p) -
            actualWeightedProgressionCenter s N (p * r) (N - 2 * p) (lowProductLogWeight N p))
          else 0)| ≤ (2 / Real.log (2 : ℝ)) * Real.log (N : ℝ) * E (p * r) := by
    intro p hp r hr
    obtain ⟨hpPos, hpQ⟩ := Finset.mem_Icc.mp (hps hp)
    have hpNle : p ≤ N := hpQ.trans hQN
    have hrPos : 0 < r := (Finset.mem_Icc.mp hr).1
    have hRN : R ≤ N := (Nat.le_mul_of_pos_left R hpPos).trans ((hPR p hp).trans hQN)
    have hrN : r ≤ N := (Finset.mem_Icc.mp hr).2.trans hRN
    have houter0 : 0 ≤ Real.log (p : ℝ) / Real.log (N : ℝ) :=
      div_nonneg (Real.log_natCast_nonneg p) hL.le
    have houter : |Real.log (p : ℝ) / Real.log (N : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg houter0]
      apply (div_le_iff₀ hL).mpr
      simpa using Real.log_le_log (by exact_mod_cast hpPos) (by exact_mod_cast hpNle)
    have hbeta : |lowProductCoefficient U V r| ≤ Real.log (N : ℝ) :=
      (lowProductCoefficient_abs_le_log U V r).trans
        (Real.log_le_log (by exact_mod_cast hrPos) (by exact_mod_cast hrN))
    by_cases hunit : (p * r).Coprime N
    · simp only [ite_eq_left hunit]
      dsimp only [E]
      rw [unitFullSourcePrefixMaxError, ite_eq_left hunit]
      rw [abs_mul, abs_mul]
      have houterBeta := mul_le_mul houter hbeta
        (abs_nonneg (lowProductCoefficient U V r)) (by norm_num : (0 : ℝ) ≤ 1)
      have hrow := actualLogProgression_error_le s N (p * r) p hpPos (hpN p hp)
      have hmul := mul_le_mul houterBeta hrow (abs_nonneg _)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1) hL.le)
      nlinarith only [hmul]
    · simp [hunit, E, unitFullSourcePrefixMaxError]
  unfold actualLowProgressionDefectSum
  simp only [Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ ps, ∑ r ∈ Finset.Icc 1 R,
        |(Real.log (p : ℝ) / Real.log (N : ℝ)) *
          (if (p * r).Coprime N then lowProductCoefficient U V r *
            (actualWeightedProgression s N (p * r) (N - 2 * p) (lowProductLogWeight N p) -
              actualWeightedProgressionCenter s N (p * r) (N - 2 * p) (lowProductLogWeight N p))
            else 0)| := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro p hp
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ ps, ∑ r ∈ Finset.Icc 1 R,
        (2 / Real.log (2 : ℝ)) * Real.log (N : ℝ) * E (p * r) := by
      apply Finset.sum_le_sum
      intro p hp
      exact Finset.sum_le_sum (fun r hr => hterm p hp r hr)
    _ = ((2 / Real.log (2 : ℝ)) * Real.log (N : ℝ)) *
        (∑ p ∈ ps, ∑ r ∈ Finset.Icc 1 R, E (p * r)) := by simp only [Finset.mul_sum]
    _ ≤ ((2 / Real.log (2 : ℝ)) * Real.log (N : ℝ)) *
        (∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) * E q) :=
      mul_le_mul_of_nonneg_left (product_error_sum_le_divisor_sum Q R ps E hE hps hPR) hC
    _ = _ := by simp [E, unitFullSourcePrefixMaxError, Finset.sum_filter, mul_ite,
      Finset.mul_sum]

/-- The actual-source BV part is closed at the old logarithmic modulus boundary.
The only remaining arguments specify finite boxes and their elementary range;
no smallness estimate for the intended low-strip sum is a premise. -/
theorem actualLowProgressionDefectSum_log_precision (s : Shell) (A : ℕ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℕ in Filter.atTop, Even N → ∀ U V R Q : ℕ, ∀ ps : Finset ℕ,
        (Q : ℝ) ≤ Real.sqrt N / (Real.log N) ^ b →
        ps ⊆ Finset.Icc 1 Q →
        (∀ p ∈ ps, p * R ≤ Q) → (∀ p ∈ ps, 2 * p < N) →
        |actualLowProgressionDefectSum s N U V R ps| ≤ C * N / (Real.log N) ^ A := by
  obtain ⟨b, hb, Cavg, hCavg, havg⟩ :=
    actualFullPrefixBV_unconditional s (2 * A + 12)
  let K : ℝ := 2 / Real.log (2 : ℝ)
  let D : ℝ := 16 * (fullSourceEnvelopeConstant + Cavg + 1)
  have hK : 0 < K := by dsimp [K]; positivity
  have hD : 0 < D := by
    dsimp [D]
    have henv := fullSourceEnvelopeConstant_pos
    positivity
  have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨b, hb, K * D, mul_pos hK hD, ?_⟩
  filter_upwards [havg, hlog.eventually_ge_atTop 1, Filter.eventually_ge_atTop (2 : ℕ)]
    with N hBV hL hN
  intro heven U V R Q ps hQ hps hPR hpN
  have hQN : Q ≤ N := sourceGlobalGrid_bv_range_le_target N Q b hb (by omega) hL hQ
  let S : Finset ℕ := (Finset.Icc 1 Q).filter (fun q => q.Coprime N)
  have hS : S ⊆ Finset.Icc 1 N := by
    intro q hq
    obtain ⟨hqrange, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hqrange
    exact Finset.mem_Icc.mpr ⟨hq1, hqQ.trans hQN⟩
  have hweighted := actualSource_fullPrefix_weighted_bound_of_average s N A S Cavg
    hCavg.le hS hL (hBV heven Q hQ)
  have hfinite := actualLowProgressionDefectSum_abs_le s N U V R Q ps
    (by omega) hQN hps hPR hpN
  calc
    _ ≤ K * Real.log (N : ℝ) *
        ∑ q ∈ S, (q.divisors.card : ℝ) * fullSourcePrefixMaxError (actualSource s) N q := hfinite
    _ = K * (Real.log (N : ℝ) *
        ∑ q ∈ S, (q.divisors.card : ℝ) * fullSourcePrefixMaxError (actualSource s) N q) := by ring
    _ ≤ K * (D * N / (Real.log N) ^ A) :=
      mul_le_mul_of_nonneg_left hweighted hK.le
    _ = _ := by ring

/-- On an actual divisibility hit, the total logarithmic weight is exactly the
original denominator; the source is not replaced by a profile. -/
theorem actualSource_logWeight_reflection (s : Shell) (N p r w : ℕ) (hp : 0 < p) :
    actualSource s N (N - p * r * w) * lowProductLogWeight N p (N - p * r * w) =
      actualSource s N (N - p * r * w) / Real.log ((r * w : ℕ) : ℝ) := by
  by_cases hF : actualSource s N (N - p * r * w) = 0
  · simp [hF]
  · have hpos : 0 < N - p * r * w := lt_trans (by decide : 0 < 1)
      (actualSource_nonzero_gt_one s N (N - p * r * w) hF)
    have hprod : p * r * w ≤ N := (Nat.sub_pos_iff_lt.mp hpos).le
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    have hratio : (((p * r * w : ℕ) : ℝ) / (p : ℝ)) = ((r * w : ℕ) : ℝ) := by
      push_cast
      field_simp
    unfold lowProductLogWeight
    rw [Nat.sub_sub_self hprod, hratio,
      max_eq_right (div_nonneg (by norm_num) (Real.log_natCast_nonneg (r * w)))]
    ring

theorem lowProductPrimePowerPrefix_sub_eq_interval (N ell k U X : ℕ)
    (hUX : U ≤ X) :
    lowProductPrimePowerPrefix N ell k X - lowProductPrimePowerPrefix N ell k U =
      ∑ d ∈ (Finset.Ioc U X).filter (fun d => d.Coprime N),
        muR d / ((d * ell ^ (k + 1)).totient : ℝ) := by
  have hsub : (Finset.Icc 1 U).filter (fun d => d.Coprime N) ⊆
      (Finset.Icc 1 X).filter (fun d => d.Coprime N) := by
    intro d hd
    obtain ⟨hdrange, hdN⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hdrange).1,
        (Finset.mem_Icc.mp hdrange).2.trans hUX⟩, hdN⟩
  unfold lowProductPrimePowerPrefix
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  apply Finset.sum_congr
  · ext d
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  · intro d hd
    rfl

theorem lowProductPrimePowerPrefix_sub_abs_le (N ell k U X : ℕ)
    (hell : ell.Prime) (hellN : ell.Coprime N) (E : ℝ)
    (hX : |gyMassPartial X (ell * N)| ≤ E)
    (hU : |gyMassPartial U (ell * N)| ≤ E)
    (hXe : |gyMassPartial (X / ell) (ell * N)| ≤ E)
    (hUe : |gyMassPartial (U / ell) (ell * N)| ≤ E) :
    |lowProductPrimePowerPrefix N ell k X - lowProductPrimePowerPrefix N ell k U| ≤
      4 * E / ((ell ^ (k + 1)).totient : ℝ) := by
  have hid : lowProductPrimePowerPrefix N ell k X -
      lowProductPrimePowerPrefix N ell k U =
      ((gyMassPartial X (ell * N) - gyMassPartial U (ell * N)) -
        (1 / (ell : ℝ)) *
          (gyMassPartial (X / ell) (ell * N) - gyMassPartial (U / ell) (ell * N))) /
        ((ell ^ (k + 1)).totient : ℝ) := by
    rw [lowProductPrimePowerPrefix_eq_gy N ell k X hell hellN,
      lowProductPrimePowerPrefix_eq_gy N ell k U hell hellN]
    ring
  have hepos : (0 : ℝ) < ell := by exact_mod_cast hell.pos
  have heone : (1 : ℝ) ≤ ell := by exact_mod_cast hell.one_le
  have hcoef : |1 / (ell : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one hepos).mpr heone
  rw [hid, abs_div, abs_of_nonneg
    (show (0 : ℝ) ≤ ((ell ^ (k + 1)).totient : ℝ) by positivity)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ |gyMassPartial X (ell * N) - gyMassPartial U (ell * N)| +
        |(1 / (ell : ℝ)) *
          (gyMassPartial (X / ell) (ell * N) - gyMassPartial (U / ell) (ell * N))| :=
      abs_sub _ _
    _ ≤ (|gyMassPartial X (ell * N)| + |gyMassPartial U (ell * N)|) +
        (|gyMassPartial (X / ell) (ell * N)| + |gyMassPartial (U / ell) (ell * N)|) := by
      apply add_le_add (abs_sub _ _) _
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)).trans
        (by simpa only [one_mul] using
          (abs_sub (gyMassPartial (X / ell) (ell * N))
            (gyMassPartial (U / ell) (ell * N))))
    _ ≤ 4 * E := by linarith

/-- Actual GY applied uniformly to the auxiliary even integer `ell*N`.
The single lower-window premise implies all four required prefix windows. -/
theorem lowProductPrimePowerInterval_log_precision (rho : ℝ) (A : ℕ) (hrho : 0 < rho) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, Even N →
      ∀ ell k U X : ℕ, ell.Prime → ell.Coprime N → U ≤ X →
        ((ell * N : ℕ) : ℝ) ^ rho ≤ (U / ell : ℕ) → X ≤ ell * N →
        |lowProductPrimePowerPrefix N ell k X - lowProductPrimePowerPrefix N ell k U| ≤
          C / (Real.log (N : ℝ)) ^ A / ((ell ^ (k + 1)).totient : ℝ) := by
  obtain ⟨C, hC, hGY⟩ := gyUniform_nat_log_precision rho (A : ℝ) hrho
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hGY
  refine ⟨4 * C, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop M, Filter.eventually_ge_atTop (3 : ℕ)]
    with N hNM hN3
  intro heven ell k U X hell hellN hUX hlow hhigh
  have hND : N ≤ ell * N := by
    simpa using Nat.mul_le_mul_right N hell.one_le
  have hDlarge : M ≤ ell * N := hNM.trans hND
  have hevenD : Even (ell * N) := by
    obtain ⟨t, ht⟩ := heven
    refine ⟨ell * t, ?_⟩
    rw [ht]
    ring
  have hUlow : ((ell * N : ℕ) : ℝ) ^ rho ≤ (U : ℝ) :=
    hlow.trans (by exact_mod_cast Nat.div_le_self U ell)
  have hXlow : ((ell * N : ℕ) : ℝ) ^ rho ≤ (X : ℝ) :=
    hUlow.trans (by exact_mod_cast hUX)
  have hXelow : ((ell * N : ℕ) : ℝ) ^ rho ≤ ((X / ell : ℕ) : ℝ) :=
    hlow.trans (by exact_mod_cast Nat.div_le_div_right hUX)
  have hUhigh : U ≤ ell * N := hUX.trans hhigh
  have hXehigh : X / ell ≤ ell * N := (Nat.div_le_self _ _).trans hhigh
  have hUehigh : U / ell ≤ ell * N := (Nat.div_le_self _ _).trans hUhigh
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlog : Real.log (N : ℝ) ≤ Real.log ((ell * N : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) (by exact_mod_cast hND)
  have htransfer : C / Real.log ((ell * N : ℕ) : ℝ) ^ A ≤ C / Real.log (N : ℝ) ^ A :=
    div_le_div_of_nonneg_left hC.le (pow_pos hLpos A)
      (pow_le_pow_left₀ hLpos.le hlog A)
  have hbound (y : ℕ) (hylo : ((ell * N : ℕ) : ℝ) ^ rho ≤ (y : ℝ))
      (hyhi : y ≤ ell * N) :
      |gyMassPartial y (ell * N)| ≤ C / Real.log (N : ℝ) ^ A := by
    have hb := (hM (ell * N) hDlarge y hylo hyhi hevenD).1
    have hb' : |gyMassPartial y (ell * N)| ≤ C / Real.log ((ell * N : ℕ) : ℝ) ^ A := by
      simpa only [Real.rpow_natCast] using hb
    exact hb'.trans htransfer
  have hfinite := lowProductPrimePowerPrefix_sub_abs_le N ell k U X hell hellN
    (C / Real.log (N : ℝ) ^ A) (hbound X hXlow hhigh)
    (hbound U hUlow hUhigh) (hbound (X / ell) hXelow hXehigh)
    (hbound (U / ell) hlow hUehigh)
  exact hfinite.trans_eq (by ring)


#print axioms lowProductPrimePowerPrefix_sub_eq_interval
#print axioms lowProductPrimePowerPrefix_sub_abs_le
#print axioms lowProductPrimePowerInterval_log_precision
#print axioms actualWeightedProgression_error_le
#print axioms actualLogProgression_error_le
#print axioms actualLowProgressionDefectSum_abs_le
#print axioms actualLowProgressionDefectSum_log_precision
#print axioms actualSource_logWeight_reflection

end GoldbachChowla.TypeIIDefects
