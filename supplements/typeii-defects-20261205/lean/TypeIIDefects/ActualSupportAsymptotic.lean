import TypeIIDefects.ActualSupportRectangle
import TypeIIDefects.OneRootSchedule
import TypeIIDefects.OneRootDenominator
import Mathlib.NumberTheory.Chebyshev

/-! Unconditional fixed-power row and rectangle bounds for the original source.
In particular the support-cardinality argument in the finite Type II theorem
is supplied here, rather than assumed. Centered residuals are not counted. -/

set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Topology Classical

namespace GoldbachChowla.TypeIIDefects

def oneRootRectangleConstant (ε : ℝ) : ℝ :=
  32 * Real.exp 1 / oneRootScheduleExponent ε + 1024

theorem oneRoot_originalRow_uniform (s : Shell) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 1 < N ∧ ∀ A H : ℕ, A ≠ 0 →
      ε * Real.log N ≤ Real.log H →
      ((actualSourceRow s N A H (2*H)).card : ℝ) ≤
        (8 / oneRootScheduleExponent ε) * H * typeIITotientRatio A / Real.log N +
          1024 * H / (Real.log N)^6 := by
  have hγ := oneRootScheduleExponent_pos ε hε
  filter_upwards [oneRootLevel_schedule s ε hε] with N hschedule
  obtain ⟨hN, hR, hRlog, hRup, hcut, herr⟩ := hschedule
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hLR : 0 < Real.log (oneRootLevel ε N) :=
    lt_of_lt_of_le (mul_pos (div_pos hγ (by norm_num)) hL) hRlog
  have hR2 : 1 < oneRootLevel ε N := by
    by_contra h
    have heq : oneRootLevel ε N = 1 := by omega
    simp only [heq, Nat.cast_one, Real.log_one] at hLR
    exact (lt_irrefl 0 hLR)
  refine ⟨hN, ?_⟩
  intro A H hA hH
  have hκ := typeIITotientRatio_nonneg A
  have hinv := oneRootFiniteDenominator_inv_le A (oneRootLevel ε N) hA hR2
  have hmain : (H : ℝ) / oneRootFiniteDenominator A (oneRootLevel ε N) ≤
      (8 / oneRootScheduleExponent ε) * H * typeIITotientRatio A / Real.log N := by
    calc
      _ = (H : ℝ) * (1 / oneRootFiniteDenominator A (oneRootLevel ε N)) := by ring
      _ ≤ (H : ℝ) * ((2 * typeIITotientRatio A) / Real.log (oneRootLevel ε N)) :=
        mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg H)
      _ ≤ (H : ℝ) * ((2 * typeIITotientRatio A) /
          ((oneRootScheduleExponent ε / 4) * Real.log N)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg H)
        exact div_le_div_of_nonneg_left (by positivity)
          (mul_pos (div_pos hγ (by norm_num)) hL) hRlog
      _ = _ := by field_simp; ring
  exact (actualSourceRow_dyadic_card_le s N A (oneRootLevel ε N) H hR hcut).trans
    (add_le_add hmain (herr H hH))

/-- The actual support bound needed by the finite signed Type II theorem.
Only the geometrical fixed-power lower bound on the integer row length remains.
There is no sieve/counting hypothesis, and no averaging over targets N. -/
theorem actualTypeIISupport_uniform_card (s : Shell) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 1 < N ∧ ∀ p V M H : ℕ, p.Prime → 1 ≤ M →
      ε * Real.log N ≤ Real.log H →
      ((actualTypeIISupport s N p V (Finset.Ico M (2*M)) (Finset.Ico H (2*H))).card : ℝ) ≤
        oneRootRectangleConstant ε * M * H / Real.log N := by
  have hγ := oneRootScheduleExponent_pos ε hε
  have hnlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [oneRoot_originalRow_uniform s ε hε, hnlog.eventually_ge_atTop 1]
    with N hrow hLN
  obtain ⟨hN, hrows⟩ := hrow
  have hL : 0 < Real.log (N : ℝ) := by linarith
  refine ⟨hN, ?_⟩
  intro p V M H hp hM hH
  have hrow' : ∀ d ∈ Finset.Ico M (2*M),
      ((originalSourceRow s N (p*d) (Finset.Ico H (2*H))).card : ℝ) ≤
        (8 / oneRootScheduleExponent ε) * H * typeIITotientRatio (p*d) / Real.log N +
          1024 * H / (Real.log N)^6 := by
    intro d hd
    have hdpos : 0 < d := by have := (Finset.mem_Ico.mp hd).1; omega
    simpa only [originalSourceRow, actualSourceRow] using
      hrows (p*d) H (Nat.mul_ne_zero hp.ne_zero (Nat.ne_of_gt hdpos)) hH
  have hfinite := actualTypeIISupport_card_le_of_original_row_bound s N p V M H
    (8 / oneRootScheduleExponent ε) (1024 * H / (Real.log N)^6)
    hp hM hN (by positivity) hrow'
  have hpow : Real.log (N : ℝ) ≤ (Real.log N)^6 := by
    simpa using pow_le_pow_right₀ hLN (by norm_num : (1 : ℕ) ≤ 6)
  calc
    _ ≤ 4 * (8 / oneRootScheduleExponent ε) * Real.exp 1 * M * H / Real.log N +
        M * (1024 * H / (Real.log N)^6) := hfinite
    _ ≤ 4 * (8 / oneRootScheduleExponent ε) * Real.exp 1 * M * H / Real.log N +
        M * (1024 * H / Real.log N) := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
      exact div_le_div_of_nonneg_left (by positivity) hL hpow
    _ = _ := by unfold oneRootRectangleConstant; ring

def typeIIDyadicPrimes (P : ℕ) : Finset ℕ :=
  (Finset.Ico P (2*P)).filter Nat.Prime

theorem typeIIDyadicPrimes_log_sum_le (P : ℕ) :
    (∑ p ∈ typeIIDyadicPrimes P, Real.log (p : ℝ)) ≤ 6 * P := by
  have hsub : typeIIDyadicPrimes P ⊆ (Finset.Ioc 0 (2*P)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpI, hpprime⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨hpprime.pos, (Finset.mem_Ico.mp hpI).2.le⟩, hpprime⟩
  have hlog4 : Real.log (4 : ℝ) ≤ 3 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<4)
    norm_num at hh
    exact hh
  calc
    _ ≤ ∑ p ∈ (Finset.Ioc 0 (2*P)).filter Nat.Prime, Real.log (p : ℝ) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun p _ _ => Real.log_natCast_nonneg p)
    _ = Chebyshev.theta ((2*P : ℕ) : ℝ) := by simp only [Chebyshev.theta, Nat.floor_natCast]
    _ ≤ Real.log 4 * ((2*P : ℕ) : ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ ≤ 3 * ((2*P : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hlog4 (Nat.cast_nonneg _)
    _ = _ := by push_cast; ring

/-- An unconditional main-scale bound for the complete original signed box.
The original source is bounded first; residual transfer requires a separate
model estimate and does not use a support estimate for F-model. -/
theorem actualSignedTypeIIBox_uniform_main_scale (s : Shell) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ P M H V : ℕ, 1 ≤ M →
      ε * Real.log N ≤ Real.log H →
      |actualSignedTypeIIBox s N V (typeIIDyadicPrimes P)
        (Finset.Ico M (2*M)) (Finset.Ico H (2*H))| ≤
      6 * oneRootRectangleConstant ε * actualSourceHeight *
        ((P : ℝ) * M * H) / Real.log N := by
  filter_upwards [actualTypeIISupport_uniform_card s ε hε] with N hall
  obtain ⟨hN, hcard⟩ := hall
  intro P M H V hM hH
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hHtwo : 2 ≤ H := by
    by_contra hh
    have hz : H = 0 ∨ H = 1 := by omega
    rcases hz with hz | hz <;> simp only [hz, Nat.cast_zero, Nat.cast_one,
      Real.log_zero, Real.log_one] at hH <;>
      exact (not_le_of_gt (mul_pos hε hL)) hH
  apply actualSignedTypeIIBox_main_scale_of_support_count s N V
    (typeIIDyadicPrimes P) (Finset.Ico M (2*M)) (Finset.Ico H (2*H))
    6 (oneRootRectangleConstant ε) P M H hN
  · unfold oneRootRectangleConstant
    have hγ := oneRootScheduleExponent_pos ε hε
    positivity
  · positivity
  · positivity
  · intro z hz
    change z ∈ Finset.Ico M (2*M) ×ˢ Finset.Ico H (2*H) at hz
    obtain ⟨hd, hv⟩ := Finset.mem_product.mp hz
    have hdpos : 0 < z.1 := by have := (Finset.mem_Ico.mp hd).1; omega
    have hvpos : 1 < z.2 := by have := (Finset.mem_Ico.mp hv).1; omega
    have hle : z.2 ≤ z.1*z.2 := Nat.le_mul_of_pos_left _ hdpos
    exact ⟨hvpos.trans_le hle, hle⟩
  · exact typeIIDyadicPrimes_log_sum_le P
  · intro p hp
    exact hcard p V M H (Finset.mem_filter.mp hp).2 hM hH

#print axioms actualTypeIISupport_uniform_card
#print axioms actualSignedTypeIIBox_uniform_main_scale

end GoldbachChowla.TypeIIDefects
