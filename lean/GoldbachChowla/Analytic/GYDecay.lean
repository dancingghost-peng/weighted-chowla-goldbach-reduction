import GoldbachChowla.Analytic.ElementaryAsymptotics
import GoldbachChowla.Analytic.CenterCoefficient
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Elementary decay used when applying the classical GY estimates. The
decay theorems have no arithmetic hypothesis. Any later GY application
retains estimates for the actual two finite partial sums as explicit
premises; this module does not assert a proof of those deep estimates. -/

set_option autoImplicit false
noncomputable section
open Filter Asymptotics Topology

namespace GoldbachChowla

/-- A logarithmic power of any fixed real exponent is dominated by the
stretched exponential appearing in GY. No GY assumption is used here. -/
theorem gy_log_rpow_exp_sqrt_decay (c a : ℝ) (hc : 0 < c) :
    Tendsto (fun N : ℕ => (Real.log N) ^ a *
      Real.exp (-c * Real.sqrt (Real.log N))) atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun N : ℕ => Real.sqrt (Real.log N)) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlog
  have hbase :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2*a) c hc).comp hsqrt
  have hp (N : ℕ) : (Real.sqrt (Real.log N)) ^ (2*a) = (Real.log N) ^ a := by
    rw [Real.rpow_mul (Real.sqrt_nonneg _) 2 a]
    have hsquare : (Real.sqrt (Real.log N)) ^ (2 : ℝ) = Real.log N := by
      rw [Real.rpow_ofNat, Real.sq_sqrt (Real.log_natCast_nonneg N)]
    rw [hsquare]
  change Tendsto (fun N : ℕ => (Real.sqrt (Real.log N)) ^ (2*a) *
    Real.exp (-c * Real.sqrt (Real.log N))) atTop (𝓝 0) at hbase
  simpa only [hp] using hbase

theorem gy_log_pow_exp_sqrt_decay (c : ℝ) (H : ℕ) (hc : 0 < c) :
    Tendsto (fun N : ℕ => (Real.log N) ^ (H+1) *
      Real.exp (-c * Real.sqrt (Real.log N))) atTop (𝓝 0) := by
  simpa only [Real.rpow_natCast] using
    gy_log_rpow_exp_sqrt_decay c ((H+1 : ℕ) : ℝ) hc

/-- Application of two genuine partial-sum bounds, stated at the N scale.
The partial sums are the actual mu/totient sums, not free error functions.
The exponential estimates themselves remain explicit hypotheses. -/
theorem gy_centerCoefficient_log_precision_of_exp_bounds
    (K : ℕ → ℕ) (S : ℕ → ℝ) (c A₀ A₁ H : ℝ)
    (hc : 0 < c) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    (hK : EventuallyEven (fun N => 2 ≤ K N ∧ K N ≤ N))
    (h₀ : EventuallyEven (fun N => |gyMassPartial (K N-1) N| ≤
      A₀ * Real.exp (-c * Real.sqrt (Real.log N))))
    (h₁ : EventuallyEven (fun N => |gyLogPartial (K N-1) N - S N| ≤
      A₁ * Real.exp (-c * Real.sqrt (Real.log N)))) :
    EventuallyEven (fun N =>
      |centerCoefficient (K N) N + S N| ≤ (Real.log N) ^ (-H)) := by
  let E : ℕ → ℝ := fun N => Real.exp (-c * Real.sqrt (Real.log N))
  have hfinite := eventually_centerCoefficient_error_of_gy_bounds K S
    (fun N => A₀ * E N) (fun N => A₁ * E N)
    (EventuallyEven.mono hK (fun _ h => h.1)) h₀ h₁
  have hdecay : Tendsto (fun N : ℕ => (A₀+A₁) *
      ((Real.log N) ^ (H+1) * E N)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := A₀+A₁)).mul (gy_log_rpow_exp_sqrt_decay c (H+1) hc)
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have haux : EventuallyEven (fun N => 1 ≤ Real.log (N : ℝ) ∧
      (A₀+A₁) * ((Real.log N) ^ (H+1) * E N) ≤ 1) :=
    eventuallyEven_of_atTop ((hlog.eventually_ge_atTop 1).and
      (hdecay.eventually_le_const (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨N₀, hall⟩ := EventuallyEven.and hfinite (EventuallyEven.and hK haux)
  refine ⟨N₀, ?_⟩
  intro N hN he
  obtain ⟨hb, ⟨hklo, hkhi⟩, hlogone, hsmall⟩ := hall N hN he
  have hLpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hlogone
  have hxone : (1 : ℝ) ≤ ((K N-1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ K N-1 by omega)
  have hxpos : (0 : ℝ) < ((K N-1 : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hxone
  have hxN : ((K N-1 : ℕ) : ℝ) ≤ N := by
    exact_mod_cast (show K N-1 ≤ N by omega)
  have hlogx : |Real.log ((K N-1 : ℕ) : ℝ)| ≤ Real.log N := by
    rw [abs_of_nonneg (Real.log_nonneg hxone)]
    exact Real.log_le_log hxpos hxN
  have hE : 0 ≤ E N := (Real.exp_pos _).le
  have hfirst : |Real.log ((K N-1 : ℕ) : ℝ)| * (A₀ * E N) ≤
      Real.log N * (A₀ * E N) :=
    mul_le_mul_of_nonneg_right hlogx (mul_nonneg hA₀ hE)
  have hsecond : A₁ * E N ≤ Real.log N * (A₁ * E N) := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hlogone (mul_nonneg hA₁ hE)
  have htotal : |centerCoefficient (K N) N + S N| ≤
      (A₀+A₁) * Real.log N * E N := by
    calc
      _ ≤ |Real.log ((K N-1 : ℕ) : ℝ)| * (A₀ * E N) + A₁ * E N := hb
      _ ≤ Real.log N * (A₀ * E N) + Real.log N * (A₁ * E N) :=
        add_le_add hfirst hsecond
      _ = _ := by ring
  have hp : 0 < (Real.log N) ^ H := Real.rpow_pos_of_pos hLpos H
  have hnorm : |centerCoefficient (K N) N + S N| * (Real.log N) ^ H ≤ 1 := by
    calc
      _ ≤ ((A₀+A₁) * Real.log N * E N) * (Real.log N) ^ H :=
        mul_le_mul_of_nonneg_right htotal hp.le
      _ = (A₀+A₁) * ((Real.log N) ^ (H+1) * E N) := by
        rw [Real.rpow_add hLpos H 1, Real.rpow_one]
        ring
      _ ≤ 1 := hsmall
  have hdiv : |centerCoefficient (K N) N + S N| ≤ 1 / (Real.log N) ^ H :=
    (le_div_iff₀ hp).mpr hnorm
  simpa only [one_div, Real.rpow_neg hLpos.le H] using hdiv

/-- Conversion of the original x-scale exponential to an N-scale exponential
under the actual logarithmic range comparison. -/
theorem gy_exp_bound_of_log_comparison (c ρ : ℝ) (hc : 0 ≤ c) (hρ : 0 ≤ ρ)
    (N x : ℕ) (hrange : ρ * Real.log N ≤ Real.log x) :
    Real.exp (-c * Real.sqrt (Real.log x)) ≤
      Real.exp (-(c * Real.sqrt ρ) * Real.sqrt (Real.log N)) := by
  apply Real.exp_le_exp.mpr
  have hsqrt := Real.sqrt_le_sqrt hrange
  rw [Real.sqrt_mul hρ] at hsqrt
  have hm := mul_le_mul_of_nonpos_left hsqrt (neg_nonpos.mpr hc)
  calc
    -c * Real.sqrt (Real.log x) ≤ -c * (Real.sqrt ρ * Real.sqrt (Real.log N)) := hm
    _ = -(c * Real.sqrt ρ) * Real.sqrt (Real.log N) := by ring

/-- The classical GY estimates are premises, including their x = K N - 1
range. Their actual application implies every fixed logarithmic precision. -/
theorem gy_centerCoefficient_log_precision_of_x_exp_bounds
    (K : ℕ → ℕ) (S : ℕ → ℝ) (c ρ A₀ A₁ H : ℝ)
    (hc : 0 < c) (hρ : 0 < ρ) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    (hK : EventuallyEven (fun N => 2 ≤ K N ∧ K N ≤ N))
    (hrange : EventuallyEven (fun N =>
      ρ * Real.log N ≤ Real.log ((K N-1 : ℕ) : ℝ)))
    (h₀ : EventuallyEven (fun N => |gyMassPartial (K N-1) N| ≤
      A₀ * Real.exp (-c * Real.sqrt (Real.log ((K N-1 : ℕ) : ℝ)))))
    (h₁ : EventuallyEven (fun N => |gyLogPartial (K N-1) N - S N| ≤
      A₁ * Real.exp (-c * Real.sqrt (Real.log ((K N-1 : ℕ) : ℝ))))) :
    EventuallyEven (fun N =>
      |centerCoefficient (K N) N + S N| ≤ (Real.log N) ^ (-H)) := by
  have hzero : EventuallyEven (fun N => |gyMassPartial (K N-1) N| ≤
      A₀ * Real.exp (-(c * Real.sqrt ρ) * Real.sqrt (Real.log N))) := by
    apply EventuallyEven.mono (EventuallyEven.and h₀ hrange)
    intro N h
    exact h.1.trans (mul_le_mul_of_nonneg_left
      (gy_exp_bound_of_log_comparison c ρ hc.le hρ.le N (K N-1) h.2) hA₀)
  have hone : EventuallyEven (fun N => |gyLogPartial (K N-1) N - S N| ≤
      A₁ * Real.exp (-(c * Real.sqrt ρ) * Real.sqrt (Real.log N))) := by
    apply EventuallyEven.mono (EventuallyEven.and h₁ hrange)
    intro N h
    exact h.1.trans (mul_le_mul_of_nonneg_left
      (gy_exp_bound_of_log_comparison c ρ hc.le hρ.le N (K N-1) h.2) hA₁)
  exact gy_centerCoefficient_log_precision_of_exp_bounds K S (c * Real.sqrt ρ) A₀ A₁ H
    (mul_pos hc (Real.sqrt_pos.mpr hρ)) hA₀ hA₁ hK hzero hone

end GoldbachChowla
