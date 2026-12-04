import GoldbachChowla.Analytic.CommonCoefficientRange
import GoldbachChowla.Analytic.ElementaryAsymptotics

/-! The actual retained square-divisor moduli lie in the prescribed
logarithmic BV window after the fixed cutoff exponent is chosen.
This is only a cutoff inequality and uses no distribution input. -/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace GoldbachChowla

def triangularModulusCutoff (B0 c N : ℕ) : ℕ :=
  (commonTruncation B0 N) ^ 2 * ((N - 1) / cutoff c N)

theorem triangularModulusCutoff_le_pointwise (B0 c N : ℕ) (b : ℝ)
    (hb : 0 ≤ b) (hN : 0 < N) (hL : 2 ≤ Real.log (N : ℝ))
    (hgap : 2 * (B0 : ℝ) + b + 2 ≤ (c : ℝ)) :
    ((triangularModulusCutoff B0 c N : ℕ) : ℝ) ≤
        Real.sqrt N / (Real.log N) ^ b ∧ triangularModulusCutoff B0 c N ≤ N := by
  let L : ℝ := Real.log (N : ℝ)
  let B : ℕ := commonTruncation B0 N
  let K : ℕ := cutoff c N
  let D : ℕ := (N - 1) / K
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNone : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hL
  have hLone : 1 ≤ L := (by norm_num : (1 : ℝ) ≤ 2).trans hL
  have hLbpos : 0 < L ^ b := Real.rpow_pos_of_pos hLpos b
  have hLb : 1 ≤ L ^ b := Real.one_le_rpow hLone hb
  have hBupper : (B : ℝ) ≤ 2 * L ^ B0 := by
    have hceil : (B : ℝ) ≤ L ^ B0 + 1 :=
      (Nat.ceil_lt_add_one (pow_nonneg hLpos.le B0)).le
    have hpowone : 1 ≤ L ^ B0 := one_le_pow₀ hLone
    linarith
  have hBsq : (B : ℝ) ^ 2 ≤ 4 * (L ^ B0) ^ 2 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg B) hBupper 2).trans_eq (by ring)
  have hKposNat : 0 < K := by
    change 0 < Nat.ceil (Real.sqrt (N : ℝ) * L ^ c)
    exact Nat.ceil_pos.mpr (mul_pos (Real.sqrt_pos.mpr hNpos) (pow_pos hLpos c))
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hKposNat
  have hKlower : Real.sqrt (N : ℝ) * L ^ c ≤ (K : ℝ) :=
    Nat.le_ceil _
  have hDcast : (D : ℝ) ≤ (N : ℝ) / (K : ℝ) := by
    have hDnat : D ≤ N / K := Nat.div_le_div_right (Nat.sub_le N 1)
    exact (Nat.cast_le.mpr hDnat).trans Nat.cast_div_le
  have hlogs : 4 * (L ^ B0) ^ 2 * L ^ b ≤ L ^ c := by
    have hfour : (4 : ℝ) ≤ L ^ 2 := by nlinarith [sq_nonneg (L - 2)]
    have hexp : (((2 * B0 + 2 : ℕ) : ℝ) + b) ≤ (c : ℝ) := by
      push_cast
      linarith
    calc
      _ ≤ L ^ 2 * (L ^ B0) ^ 2 * L ^ b := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hfour (sq_nonneg _)) hLbpos.le
      _ = L ^ (2 * B0 + 2) * L ^ b := by
        rw [show 2 * B0 + 2 = B0 * 2 + 2 by omega, pow_add, pow_mul]
        ring
      _ = L ^ (((2 * B0 + 2 : ℕ) : ℝ) + b) := by
        rw [Real.rpow_add hLpos, Real.rpow_natCast]
      _ ≤ L ^ (c : ℝ) := Real.rpow_le_rpow_of_exponent_le hLone hexp
      _ = L ^ c := Real.rpow_natCast _ _
  have hnum : (N : ℝ) * L ^ c ≤ Real.sqrt (N : ℝ) * (K : ℝ) := by
    calc
      _ = Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ) * L ^ c) := by
        rw [← mul_assoc, Real.mul_self_sqrt hNpos.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left hKlower (Real.sqrt_nonneg _)
  have hQtimes : ((triangularModulusCutoff B0 c N : ℕ) : ℝ) * L ^ b ≤ Real.sqrt (N : ℝ) := by
    calc
      _ = (B : ℝ) ^ 2 * (D : ℝ) * L ^ b := by
        change (((B ^ 2 * D : ℕ) : ℝ) * L ^ b) = _
        rw [Nat.cast_mul, Nat.cast_pow]
      _ ≤ (4 * (L ^ B0) ^ 2) * ((N : ℝ) / (K : ℝ)) * L ^ b :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hBsq hDcast (Nat.cast_nonneg D) (by positivity)) hLbpos.le
      _ = ((N : ℝ) / (K : ℝ)) * (4 * (L ^ B0) ^ 2 * L ^ b) := by ring
      _ ≤ ((N : ℝ) / (K : ℝ)) * L ^ c :=
        mul_le_mul_of_nonneg_left hlogs (div_nonneg hNpos.le hKpos.le)
      _ = (N : ℝ) * L ^ c / (K : ℝ) := by ring
      _ ≤ Real.sqrt (N : ℝ) := (div_le_iff₀ hKpos).mpr hnum
  have hQ : ((triangularModulusCutoff B0 c N : ℕ) : ℝ) ≤ Real.sqrt N / L ^ b :=
    (le_div_iff₀ hLbpos).mpr hQtimes
  have hsqrtN : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨hNpos.le, ?_⟩
    nlinarith [mul_nonneg hNpos.le (sub_nonneg.mpr hNone)]
  have hdiv : Real.sqrt (N : ℝ) / L ^ b ≤ Real.sqrt (N : ℝ) := by
    apply (div_le_iff₀ hLbpos).mpr
    exact le_mul_of_one_le_right (Real.sqrt_nonneg _) hLb
  have hQN : triangularModulusCutoff B0 c N ≤ N := by
    exact_mod_cast hQ.trans (hdiv.trans hsqrtN)
  exact ⟨hQ, hQN⟩

theorem eventually_triangularModulusCutoff_le (B0 c : ℕ) (b : ℝ)
    (hb : 0 ≤ b) (hgap : 2 * (B0 : ℝ) + b + 2 ≤ (c : ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      ((triangularModulusCutoff B0 c N : ℕ) : ℝ) ≤ Real.sqrt N / (Real.log N) ^ b ∧
        triangularModulusCutoff B0 c N ≤ N := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop 2, eventually_ge_atTop (1 : ℕ)] with N hL hN
  exact triangularModulusCutoff_le_pointwise B0 c N b hb hN hL hgap

theorem eventually_triangularModulusCutoff_le_of_strict_gap (B0 c : ℕ) (b : ℝ)
    (hb : 0 ≤ b) (hgap : 2 * (B0 : ℝ) + b + 10 < (c : ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      ((triangularModulusCutoff B0 c N : ℕ) : ℝ) ≤ Real.sqrt N / (Real.log N) ^ b ∧
        triangularModulusCutoff B0 c N ≤ N := by
  apply eventually_triangularModulusCutoff_le B0 c b hb
  linarith

end GoldbachChowla
