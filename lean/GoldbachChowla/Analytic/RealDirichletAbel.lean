import GoldbachChowla.Analytic.LogKernelTail
import Mathlib.NumberTheory.AbelSummation

/-! Uniform finite real Dirichlet tails from an actual coefficient-sum
bound, including the logarithm-weighted tail. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Finset

namespace GoldbachChowla

private theorem abel_log_ge_one {N : ℕ} (hN : 1 < (N : ℝ))
    (hlogN : 1 ≤ Real.log (N : ℝ)) {t : ℝ} (ht : (N : ℝ) ≤ t) :
    1 < t ∧ 1 ≤ Real.log t := by
  exact ⟨hN.trans_le ht, hlogN.trans (Real.log_le_log (by linarith) ht)⟩

/-- A common finite Abel estimate for weights bounded by `log t / t`
whose derivatives are bounded by `3 log t / t²`. -/
theorem realDirichletAbel_weighted_tail_bound (a : ℕ → ℝ) (p : ℕ)
    (C : ℝ) (N M : ℕ) (f f' : ℝ → ℝ)
    (hNM : N ≤ M) (hN : 1 < (N : ℝ)) (hlogN : 1 ≤ Real.log (N : ℝ))
    (hC : 0 < C)
    (hM : ∀ t : ℝ, (N : ℝ) ≤ t →
      |∑ k ∈ Icc 0 ⌊t⌋₊, a k| ≤ C * t / (Real.log t) ^ (p + 4))
    (hderiv : ∀ t : ℝ, (N : ℝ) ≤ t → HasDerivAt f (f' t) t)
    (hcont : ContinuousOn f' (Set.Icc (N : ℝ) M))
    (hf : ∀ t : ℝ, (N : ℝ) ≤ t → |f t| ≤ Real.log t / t)
    (hfp : ∀ t : ℝ, (N : ℝ) ≤ t → |f' t| ≤ 3 * Real.log t / t ^ 2) :
    |∑ n ∈ Ioc N M, f n * a n| ≤ 8 * C / (Real.log (N : ℝ)) ^ (p + 1) := by
  have hlogNpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hlogN
  have hbdy (t : ℝ) (ht : (N : ℝ) ≤ t) :
      |f t * ∑ k ∈ Icc 0 ⌊t⌋₊, a k| ≤ C / (Real.log (N : ℝ)) ^ (p + 1) := by
    obtain ⟨ht1, hlt⟩ := abel_log_ge_one hN hlogN ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht1
    have hl0 : 0 < Real.log t := lt_of_lt_of_le zero_lt_one hlt
    have hlogle : Real.log (N : ℝ) ≤ Real.log t := Real.log_le_log (by linarith) ht
    have hp : (Real.log (N : ℝ)) ^ (p + 1) ≤ (Real.log t) ^ (p + 3) := by
      calc
        _ ≤ (Real.log t) ^ (p + 1) := by gcongr
        _ ≤ (Real.log t) ^ (p + 3) := by
          calc
            _ ≤ (Real.log t) ^ (p + 1) * (Real.log t) ^ 2 :=
              le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlt)
            _ = _ := by rw [← pow_add]
    calc
      _ = |f t| * |∑ k ∈ Icc 0 ⌊t⌋₊, a k| := abs_mul _ _
      _ ≤ (Real.log t / t) * (C * t / (Real.log t) ^ (p + 4)) :=
        mul_le_mul (hf t ht) (hM t ht) (abs_nonneg _) (by positivity)
      _ = C / (Real.log t) ^ (p + 3) := by
        rw [show p + 4 = (p + 3) + 1 by omega, pow_succ]
        field_simp
      _ ≤ C / (Real.log (N : ℝ)) ^ (p + 1) :=
        div_le_div_of_nonneg_left hC.le (by positivity) hp
  have hintpoint (t : ℝ) (ht : (N : ℝ) ≤ t) :
      |deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, a k| ≤
        (3 * C) * (1 / (t * (Real.log t) ^ (p + 2))) := by
    obtain ⟨ht1, hlt⟩ := abel_log_ge_one hN hlogN ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht1
    have hl0 : 0 < Real.log t := lt_of_lt_of_le zero_lt_one hlt
    have hp : (Real.log t) ^ (p + 2) ≤ (Real.log t) ^ (p + 3) := by
      rw [show p + 3 = (p + 2) + 1 by omega, pow_succ]
      exact le_mul_of_one_le_right (by positivity) hlt
    calc
      _ = |f' t| * |∑ k ∈ Icc 0 ⌊t⌋₊, a k| := by
        rw [(hderiv t ht).deriv, abs_mul]
      _ ≤ (3 * Real.log t / t ^ 2) * (C * t / (Real.log t) ^ (p + 4)) :=
        mul_le_mul (hfp t ht) (hM t ht) (abs_nonneg _) (by positivity)
      _ = (3 * C) / (t * (Real.log t) ^ (p + 3)) := by
        rw [show p + 4 = (p + 3) + 1 by omega, pow_succ]
        field_simp
        <;> ring
      _ ≤ (3 * C) / (t * (Real.log t) ^ (p + 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hp ht0.le)
      _ = _ := by ring
  have hint : |∫ t in Set.Ioc (N : ℝ) M, deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, a k| ≤
      3 * C / (Real.log (N : ℝ)) ^ (p + 1) := by
    have hnorm := norm_integral_le_of_norm_le
      (f := fun t : ℝ => deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, a k)
      ((logKernelTail_integrable_Ioc p (N : ℝ) (M : ℝ) hN).const_mul (3 * C))
      (ae_restrict_of_forall_mem measurableSet_Ioc
        (fun t ht => by simpa only [Real.norm_eq_abs] using hintpoint t ht.1.le))
    have htail : (∫ t : ℝ in Set.Ioc (N : ℝ) M,
        1 / (t * (Real.log t) ^ (p + 2))) ≤
        1 / (Real.log (N : ℝ)) ^ (p + 1) := by
      apply (logKernelTail_integral_Ioc_le p (N : ℝ) M hN (by exact_mod_cast hNM)).trans
      apply one_div_le_one_div_of_le (by positivity)
      have hp : (1 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le p)
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (Real.log (N : ℝ)) ^ (p + 1))
    calc
      _ ≤ ∫ t : ℝ in Set.Ioc (N : ℝ) M,
          (3 * C) * (1 / (t * (Real.log t) ^ (p + 2))) := by
        simpa only [Real.norm_eq_abs] using hnorm
      _ = (3 * C) * ∫ t : ℝ in Set.Ioc (N : ℝ) M,
          1 / (t * (Real.log t) ^ (p + 2)) := integral_const_mul _ _
      _ ≤ (3 * C) * (1 / (Real.log (N : ℝ)) ^ (p + 1)) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
      _ = _ := by ring
  have hfint : IntegrableOn (deriv f) (Set.Icc (N : ℝ) M) :=
    hcont.integrableOn_Icc.congr_fun
      (fun t ht => (hderiv t ht.1).deriv.symm) measurableSet_Icc
  rw [sum_mul_eq_sub_sub_integral_mul' a hNM
    (fun t ht => (hderiv t ht.1).differentiableAt) hfint]
  have hbM : |f M * ∑ k ∈ Icc 0 M, a k| ≤ C / (Real.log (N : ℝ)) ^ (p + 1) := by
    simpa only [Nat.floor_natCast] using hbdy M (by exact_mod_cast hNM)
  have hbN : |f N * ∑ k ∈ Icc 0 N, a k| ≤ C / (Real.log (N : ℝ)) ^ (p + 1) := by
    simpa only [Nat.floor_natCast] using hbdy N le_rfl
  calc
    _ ≤ |f M * ∑ k ∈ Icc 0 M, a k - f N * ∑ k ∈ Icc 0 N, a k| +
        |∫ t in Set.Ioc (N : ℝ) M, deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, a k| := abs_sub _ _
    _ ≤ (|f M * ∑ k ∈ Icc 0 M, a k| + |f N * ∑ k ∈ Icc 0 N, a k|) +
        |∫ t in Set.Ioc (N : ℝ) M, deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, a k| :=
      add_le_add (abs_sub _ _) le_rfl
    _ ≤ (C / (Real.log (N : ℝ)) ^ (p + 1) + C / (Real.log (N : ℝ)) ^ (p + 1)) +
        3 * C / (Real.log (N : ℝ)) ^ (p + 1) :=
      add_le_add (add_le_add hbM hbN) hint
    _ ≤ _ := by
      have hpos : 0 ≤ C / (Real.log (N : ℝ)) ^ (p + 1) := by positivity
      calc
        _ = 5 * (C / (Real.log (N : ℝ)) ^ (p + 1)) := by ring
        _ ≤ 8 * (C / (Real.log (N : ℝ)) ^ (p + 1)) :=
          mul_le_mul_of_nonneg_right (by norm_num : (5 : ℝ) ≤ 8) hpos
        _ = _ := by ring

private theorem abel_rpow_bounds {σ t : ℝ} (hσ : 1 ≤ σ) (ht : 1 < t) :
    t ^ (-σ) ≤ 1 / t ∧ t ^ (-σ - 1) ≤ 1 / t ^ 2 := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  constructor
  · calc
      _ ≤ t ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
      _ = _ := by rw [Real.rpow_neg_one, one_div]
  · calc
      _ ≤ t ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
      _ = _ := by rw [Real.rpow_neg ht0.le, Real.rpow_two, one_div]

/-- Both finite Dirichlet tails are uniformly small throughout `1 ≤ σ ≤ 2`.
Only an explicit estimate for the actual summatory function is used. -/
theorem realDirichletAbel_tail_bound (a : ℕ → ℝ) (p : ℕ) (C σ : ℝ)
    (N M : ℕ) (hNM : N ≤ M) (hN : 1 < (N : ℝ))
    (hlogN : 1 ≤ Real.log (N : ℝ)) (hC : 0 < C) (hσ : σ ∈ Set.Icc 1 2)
    (hM : ∀ t : ℝ, (N : ℝ) ≤ t →
      |∑ k ∈ Icc 0 ⌊t⌋₊, a k| ≤ C * t / (Real.log t) ^ (p + 4)) :
    |∑ n ∈ Ioc N M, a n / (n : ℝ) ^ σ| ≤
        8 * C / (Real.log (N : ℝ)) ^ (p + 1) ∧
      |∑ n ∈ Ioc N M, a n * Real.log n / (n : ℝ) ^ σ| ≤
        8 * C / (Real.log (N : ℝ)) ^ (p + 1) := by
  have hσ0 : 0 ≤ σ := zero_le_one.trans hσ.1
  have hpowerDeriv (t : ℝ) (ht : (N : ℝ) ≤ t) :
      HasDerivAt (fun x : ℝ => x ^ (-σ)) (-σ * t ^ (-σ - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl (by linarith : t ≠ 0))
  have hlogDeriv (t : ℝ) (ht : (N : ℝ) ≤ t) :
      HasDerivAt (fun x : ℝ => Real.log x * x ^ (-σ))
        ((1 - σ * Real.log t) * t ^ (-σ - 1)) t := by
    have ht0 : 0 < t := by linarith
    have hpow : t ^ (-σ) = t ^ (-σ - 1) * t := by
      have hh := Real.rpow_add ht0 (-σ - 1) 1
      rw [show -σ - 1 + 1 = -σ by ring, Real.rpow_one] at hh
      exact hh
    convert (Real.hasDerivAt_log ht0.ne').mul (hpowerDeriv t ht) using 1
    rw [hpow]
    field_simp
    ring
  have hbound0 := realDirichletAbel_weighted_tail_bound a p C N M
    (fun x : ℝ => x ^ (-σ)) (fun x : ℝ => -σ * x ^ (-σ - 1))
    hNM hN hlogN hC hM hpowerDeriv
    (by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      exact (continuousAt_const.mul
        (Real.continuousAt_rpow_const _ _ (Or.inl ht0))).continuousWithinAt)
    (by
      intro t ht
      obtain ⟨ht1, hlt⟩ := abel_log_ge_one hN hlogN ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht1
      rw [abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
      exact (abel_rpow_bounds hσ.1 ht1).1.trans
        (div_le_div_of_nonneg_right hlt ht0.le))
    (by
      intro t ht
      obtain ⟨ht1, hlt⟩ := abel_log_ge_one hN hlogN ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht1
      rw [abs_mul, abs_neg, abs_of_nonneg hσ0,
        abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
      calc
        _ ≤ 2 * (1 / t ^ 2) :=
          mul_le_mul hσ.2 (abel_rpow_bounds hσ.1 ht1).2 (by positivity) (by norm_num)
        _ ≤ 3 * Real.log t / t ^ 2 := by
          rw [mul_one_div]
          gcongr
          linarith)
  have hbound1 := realDirichletAbel_weighted_tail_bound a p C N M
    (fun x : ℝ => Real.log x * x ^ (-σ))
    (fun x : ℝ => (1 - σ * Real.log x) * x ^ (-σ - 1))
    hNM hN hlogN hC hM hlogDeriv
    (by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      exact ((continuousAt_const.sub
        (continuousAt_const.mul (Real.continuousAt_log ht0))).mul
          (Real.continuousAt_rpow_const _ _ (Or.inl ht0))).continuousWithinAt)
    (by
      intro t ht
      obtain ⟨ht1, hlt⟩ := abel_log_ge_one hN hlogN ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht1
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.log t),
        abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
      calc
        _ ≤ Real.log t * (1 / t) :=
          mul_le_mul_of_nonneg_left (abel_rpow_bounds hσ.1 ht1).1 (by linarith)
        _ = _ := by ring)
    (by
      intro t ht
      obtain ⟨ht1, hlt⟩ := abel_log_ge_one hN hlogN ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht1
      have hcoeff : |1 - σ * Real.log t| ≤ 3 * Real.log t := by
        calc
          _ ≤ |(1 : ℝ)| + |σ * Real.log t| := abs_sub _ _
          _ = 1 + σ * Real.log t := by
            rw [abs_one, abs_of_nonneg (mul_nonneg hσ0 (by linarith))]
          _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hσ.2 (by linarith : 0 ≤ Real.log t)]
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
      calc
        _ ≤ (3 * Real.log t) * (1 / t ^ 2) :=
          mul_le_mul hcoeff (abel_rpow_bounds hσ.1 ht1).2 (by positivity) (by linarith)
        _ = _ := by ring)
  constructor
  · convert hbound0 using 1
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
    ring
  · convert hbound1 using 1
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
    ring

end GoldbachChowla
