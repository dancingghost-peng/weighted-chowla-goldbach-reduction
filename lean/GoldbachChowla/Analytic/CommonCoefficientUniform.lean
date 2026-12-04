import GoldbachChowla.Analytic.CommonCoefficientError
import GoldbachChowla.Analytic.CommonCoefficientRange
import GoldbachChowla.Analytic.CommonCoefficientPrecisionScale
import GoldbachChowla.Analytic.GYUniform

/-! Actual common-coefficient estimates from the finite gcd partition.
Every fixed polylogarithmic truncation admits every fixed logarithmic
precision, by increasing the precision of the proved uniform GY theorem. -/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace GoldbachChowla

theorem commonCoefficientUniform_nat_precision (B0 p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ y : ℕ,
      (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (y : ℝ) → y ≤ N → Even N →
        |commonPartialMass N (commonTruncation B0 N) y| ≤
            C / (Real.log (N : ℝ)) ^ (p + 1) ∧
          |commonPartialLog N (commonTruncation B0 N) y - singularSeries N| ≤
            C / (Real.log (N : ℝ)) ^ (p + 1) := by
  let H : ℕ := p + B0 + B0 + 2
  obtain ⟨C, hC, hGY⟩ := gyUniform_nat_log_precision ((1 : ℝ) / 12) (H : ℝ) (by norm_num)
  obtain ⟨M0, hM0⟩ := eventually_atTop.mp hGY
  refine ⟨12 * C, by positivity, ?_⟩
  filter_upwards [commonTruncation_eventually_le_twelfth_power B0,
    eventually_ge_atTop M0, eventually_ge_atTop (3 : ℕ)] with N hroot hlarge hNthree
  intro y hylow hyhigh heven
  let B : ℕ := commonTruncation B0 N
  let L : ℝ := Real.log (N : ℝ)
  let E : ℝ := C / L ^ H
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNone : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hL : 1 ≤ L := (logt_gt_one (show (3 : ℝ) ≤ N by exact_mod_cast hNthree)).le
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hB1 : 1 ≤ B := by
    have hh : (1 : ℝ) ≤ (B : ℝ) :=
      (one_le_pow₀ hL).trans (Nat.le_ceil (L ^ B0))
    exact_mod_cast hh
  have hBupper : (B : ℝ) ≤ 2 * L ^ B0 := by
    have hh := (Nat.ceil_lt_add_one (pow_nonneg hLpos.le B0)).le
    have hp : 1 ≤ L ^ B0 := one_le_pow₀ hL
    change ((Nat.ceil (L ^ B0) : ℕ) : ℝ) ≤ _
    linarith
  have hBy : B ≤ y := by
    have hpow : (N : ℝ) ^ ((1 : ℝ) / 12) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le hNone (by norm_num)
    exact_mod_cast (hroot.2.1.trans hpow).trans hylow
  have hpair : ∀ b ∈ (Finset.Icc 1 B).filter (fun b => b.Coprime N),
      ∀ r ∈ b.divisors,
        |gyMassPartial (y / r) (b * N)| ≤ E ∧
          |gyLogPartial (y / r) (b * N) - singularSeries (b * N)| ≤ E := by
    intro b hb r hr
    have hbRange := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
    have hmodge : N ≤ b * N := by
      have hh := Nat.mul_le_mul_left N hbRange.1
      simpa only [Nat.mul_one, Nat.mul_comm] using hh
    have hevenM : Even (b * N) := by
      obtain ⟨k, hk⟩ := heven
      refine ⟨b * k, ?_⟩
      rw [hk]
      ring
    have hxrange := commonCoefficient_gcd_range_pointwise N B b r y
      hroot.1 hroot.2.1 hroot.2.2 hbRange.1 hbRange.2 hr hylow hyhigh
    have hh := hM0 (b * N) (hlarge.trans hmodge) (y / r) hxrange.1 hxrange.2 hevenM
    have hlog : L ≤ Real.log (b * N : ℕ) :=
      Real.log_le_log hNpos (Nat.cast_le.mpr hmodge)
    have hp : L ^ H ≤ (Real.log (b * N : ℕ)) ^ H :=
      pow_le_pow_left₀ hLpos.le hlog H
    have htransfer : C / (Real.log (b * N : ℕ)) ^ H ≤ E :=
      div_le_div_of_nonneg_left hC.le (pow_pos hLpos H) hp
    have hh' : |gyMassPartial (y / r) (b * N)| ≤ C / (Real.log (b * N : ℕ)) ^ H ∧
        |gyLogPartial (y / r) (b * N) - singularSeries (b * N)| ≤
          C / (Real.log (b * N : ℕ)) ^ H := by
      simpa only [Real.rpow_natCast] using hh
    exact ⟨hh'.1.trans htransfer, hh'.2.trans htransfer⟩
  have hmass := commonPartialMass_error_of_gcd_gy N B y hB1 hBy E hE
    (fun b hb r hr => (hpair b hb r hr).1)
  have hlog := commonPartialLog_error_of_gcd_gy N B y hB1 hBy E E hE hE singularSeries
    (fun b hb r hr => (hpair b hb r hr).1) (fun b hb r hr => (hpair b hb r hr).2)
  have hscale := commonCoefficient_precision_scale p B0 L C (B : ℝ)
    hL hC.le (Nat.cast_nonneg B) hBupper
  change (B : ℝ) ^ 2 * E ≤ 12 * C / L ^ (p + 1) ∧
    (B : ℝ) ^ 2 * (E + 2 * L * E) ≤ 12 * C / L ^ (p + 1) at hscale
  have hypos : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have hlogy : Real.log (y : ℝ) ≤ L := Real.log_le_log hypos (Nat.cast_le.mpr hyhigh)
  have hlogE : E + 2 * Real.log (y : ℝ) * E ≤ E + 2 * L * E := by
    have hh := mul_le_mul_of_nonneg_right hlogy (show 0 ≤ 2 * E by positivity)
    nlinarith only [hh]
  exact ⟨hmass.trans hscale.1,
    hlog.trans ((mul_le_mul_of_nonneg_left hlogE (sq_nonneg (B : ℝ))).trans hscale.2)⟩

theorem commonCoefficientUniform_log_precision (B0 : ℕ) (P : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ y : ℕ,
      (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (y : ℝ) → y ≤ N → Even N →
        |commonPartialMass N (commonTruncation B0 N) y| ≤
            C / (Real.log (N : ℝ)) ^ P ∧
          |commonPartialLog N (commonTruncation B0 N) y - singularSeries N| ≤
            C / (Real.log (N : ℝ)) ^ P := by
  obtain ⟨C, hC, hbound⟩ := commonCoefficientUniform_nat_precision B0 (Nat.ceil P)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (3 : ℕ)] with N hb hNthree
  intro y hylow hyhigh heven
  have hL : 1 ≤ Real.log (N : ℝ) :=
    (logt_gt_one (show (3 : ℝ) ≤ N by exact_mod_cast hNthree)).le
  have hP : P ≤ ((Nat.ceil P + 1 : ℕ) : ℝ) :=
    (Nat.le_ceil P).trans (by exact_mod_cast Nat.le_succ (Nat.ceil P))
  have hp : (Real.log (N : ℝ)) ^ P ≤ (Real.log (N : ℝ)) ^ (Nat.ceil P + 1) := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hL hP
  have htransfer : C / (Real.log (N : ℝ)) ^ (Nat.ceil P + 1) ≤
      C / (Real.log (N : ℝ)) ^ P :=
    div_le_div_of_nonneg_left hC.le (by positivity) hp
  exact ⟨(hb y hylow hyhigh heven).1.trans htransfer,
    (hb y hylow hyhigh heven).2.trans htransfer⟩

end GoldbachChowla
