import TypeIIDefects.LowProductBV
import GoldbachChowla.Analytic.TotientSummatory

/-! Complete cancellation of the actual low-product arithmetic center coefficient. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
namespace GoldbachChowla.TypeIIDefects

theorem lowProduct_gyMassPartial_abs_le (N D y : ℕ) (hy : y ≤ N) :
    |gyMassPartial y D| ≤ Real.exp 1 * (1 + Real.log (N : ℝ)) := by
  unfold gyMassPartial
  calc
    _ ≤ ∑ d ∈ gyUnitDivisors y D, |muR d / (d.totient : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ gyUnitDivisors y D, 1 / (d.totient : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (d.totient : ℝ) by positivity)]
      exact div_le_div_of_nonneg_right (muR_abs_le_one d) (Nat.cast_nonneg _)
    _ ≤ ∑ d ∈ Finset.Icc 1 N, 1 / (d.totient : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        have hdrange := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
        exact Finset.mem_Icc.mpr ⟨hdrange.1, hdrange.2.trans hy⟩
      · intro d hd hn
        positivity
    _ ≤ _ := paper_sum_reciprocal_totient_le_exp_one N

/-- Keep the small factor `1/ell` on the two potentially short prefixes. -/
theorem lowProductPrimePowerPrefix_sub_abs_le_refined (N ell k U X : ℕ)
    (hell : ell.Prime) (hellN : ell.Coprime N) (E0 E1 : ℝ)
    (hX : |gyMassPartial X (ell * N)| ≤ E0)
    (hU : |gyMassPartial U (ell * N)| ≤ E0)
    (hXe : |gyMassPartial (X / ell) (ell * N)| ≤ E1)
    (hUe : |gyMassPartial (U / ell) (ell * N)| ≤ E1) :
    |lowProductPrimePowerPrefix N ell k X - lowProductPrimePowerPrefix N ell k U| ≤
      (2 * E0 + 2 * E1 / (ell : ℝ)) / ((ell ^ (k + 1)).totient : ℝ) := by
  have hid : lowProductPrimePowerPrefix N ell k X -
      lowProductPrimePowerPrefix N ell k U =
      ((gyMassPartial X (ell * N) - gyMassPartial U (ell * N)) -
        (1 / (ell : ℝ)) *
          (gyMassPartial (X / ell) (ell * N) - gyMassPartial (U / ell) (ell * N))) /
        ((ell ^ (k + 1)).totient : ℝ) := by
    rw [lowProductPrimePowerPrefix_eq_gy N ell k X hell hellN,
      lowProductPrimePowerPrefix_eq_gy N ell k U hell hellN]
    ring
  have hcoef : 0 ≤ 1 / (ell : ℝ) := by positivity
  rw [hid, abs_div, abs_of_nonneg
    (show (0 : ℝ) ≤ ((ell ^ (k + 1)).totient : ℝ) by positivity)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hfirst : |gyMassPartial X (ell * N) - gyMassPartial U (ell * N)| ≤ 2 * E0 :=
    (abs_sub _ _).trans (by linarith)
  have hsecond : |gyMassPartial (X / ell) (ell * N) -
      gyMassPartial (U / ell) (ell * N)| ≤ 2 * E1 :=
    (abs_sub _ _).trans (by linarith)
  calc
    _ ≤ |gyMassPartial X (ell * N) - gyMassPartial U (ell * N)| +
        |(1 / (ell : ℝ)) *
          (gyMassPartial (X / ell) (ell * N) - gyMassPartial (U / ell) (ell * N))| :=
      abs_sub _ _
    _ = |gyMassPartial X (ell * N) - gyMassPartial U (ell * N)| +
        (1 / (ell : ℝ)) * |gyMassPartial (X / ell) (ell * N) -
          gyMassPartial (U / ell) (ell * N)| := by
      rw [abs_mul, abs_of_nonneg hcoef]
    _ ≤ 2 * E0 + (1 / (ell : ℝ)) * (2 * E1) :=
      add_le_add hfirst (mul_le_mul_of_nonneg_left hsecond hcoef)
    _ = _ := by ring

/-- A fixed positive-power split gives the four genuine natural-quotient
GY windows. No endpoint is replaced by a real quotient. -/
theorem lowProduct_fourPrefix_lower_window (delta : ℝ) (hdelta : 0 < delta)
    (N ell U : ℕ) (hN : 0 < N) (hell : 0 < ell) (hellN : ell ≤ N)
    (hU : (N : ℝ) ^ delta ≤ (U : ℝ))
    (hsmall : (ell : ℝ) ≤ (N : ℝ) ^ (delta / 4))
    (hlarge : 2 ≤ (N : ℝ) ^ (delta / 4)) :
    ((ell * N : ℕ) : ℝ) ^ (delta / 8) ≤ ((U / ell : ℕ) : ℝ) := by
  let x : ℝ := (N : ℝ) ^ (delta / 4)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hellpos : (0 : ℝ) < ell := by exact_mod_cast hell
  have hx2 : 2 ≤ x := hlarge
  have hx4 : x ^ 4 = (N : ℝ) ^ delta := by
    calc
      x ^ 4 = (N : ℝ) ^ ((delta / 4) * (4 : ℝ)) :=
        (Real.rpow_mul_natCast hNpos.le (delta / 4) 4).symm
      _ = _ := by congr 1; ring
  have hD : (((ell * N : ℕ) : ℝ)) ≤ (N : ℝ) ^ 2 := by
    have he : (ell : ℝ) ≤ N := by exact_mod_cast hellN
    push_cast
    nlinarith
  have hDrange : ((ell * N : ℕ) : ℝ) ^ (delta / 8) ≤ x := by
    calc
      _ ≤ ((N : ℝ) ^ 2) ^ (delta / 8) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hD (by positivity)
      _ = (N : ℝ) ^ ((2 : ℝ) * (delta / 8)) :=
        (Real.rpow_natCast_mul hNpos.le 2 (delta / 8)).symm
      _ = x := by dsimp [x]; congr 1; ring
  have hxq : x ≤ ((U / ell : ℕ) : ℝ) := by
    by_contra hn
    have hq : ((U / ell : ℕ) : ℝ) < x := lt_of_not_ge hn
    have hmod : U % ell < ell := Nat.mod_lt U hell
    have hdiv : U < ell * (U / ell + 1) := by
      have hrepr := Nat.div_add_mod U ell
      nlinarith
    have hdivR : (U : ℝ) < (ell : ℝ) * (((U / ell : ℕ) : ℝ) + 1) := by
      exact_mod_cast hdiv
    have hfactor : (ell : ℝ) * (((U / ell : ℕ) : ℝ) + 1) <
        (ell : ℝ) * (x + 1) := mul_lt_mul_of_pos_left (by linarith) hellpos
    have hsmall' : (ell : ℝ) ≤ x := hsmall
    have hupper : (ell : ℝ) * (x + 1) ≤ x * (x + 1) :=
      mul_le_mul_of_nonneg_right hsmall' (by linarith)
    have hpoly : x * (x + 1) ≤ x ^ 4 := by
      nlinarith [sq_nonneg (x - 1), sq_nonneg (x ^ 2 - 1)]
    have hU' : x ^ 4 ≤ (U : ℝ) := hx4 ▸ hU
    linarith
  exact hDrange.trans hxq

/-- Every prime power is controlled. The short divided prefixes are paid
using their true `1/ell` coefficient, rather than asserting a GY window there. -/
theorem lowProductPrimePowerInterval_uniform_log_precision
    (delta : ℝ) (hdelta : 0 < delta) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, Even N →
      ∀ ell k U X : ℕ, ell.Prime → ell.Coprime N → ell ≤ N → U ≤ X → X ≤ N →
        (N : ℝ) ^ delta ≤ (U : ℝ) →
        |∑ d ∈ (Finset.Ioc U X).filter (fun d => d.Coprime N),
          muR d / ((d * ell ^ (k + 1)).totient : ℝ)| ≤
          C / (Real.log (N : ℝ)) ^ A / ((ell ^ (k + 1)).totient : ℝ) := by
  obtain ⟨C0, hC0, hGY⟩ := gyUniform_nat_log_precision (delta / 8) (A : ℝ) (by positivity)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hGY
  have hxinf : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (delta / 4))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < delta / 4)).comp tendsto_natCast_atTop_atTop
  have htail := (tendsto_natCast_atTop_atTop :
    Filter.Tendsto (fun N : ℕ => (N : ℝ)) Filter.atTop Filter.atTop).eventually
      (gy_polylog_power_tail (delta / 4) (by positivity) (A : ℝ))
  have hloginf : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let C : ℝ := 4 * C0 + 2 * Real.exp 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop M, Filter.eventually_ge_atTop (3 : ℕ),
    hxinf.eventually_ge_atTop 2, htail, hloginf.eventually_ge_atTop 1]
    with N hNM hN3 hxlarge htailN hLone
  intro heven ell k U X hell hellN hellle hUX hXN hU
  let L : ℝ := Real.log (N : ℝ)
  let E : ℝ := C0 / L ^ A
  let H : ℝ := Real.exp 1 * (1 + L)
  let x : ℝ := (N : ℝ) ^ (delta / 4)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNone : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hLpos : 0 < L := by dsimp [L]; linarith
  have hEpos : 0 ≤ E := by dsimp [E]; positivity
  have hHpos : 0 ≤ H := by dsimp [H]; positivity
  have hND : N ≤ ell * N := by simpa using Nat.mul_le_mul_right N hell.one_le
  have hevenD : Even (ell * N) := by
    obtain ⟨t, ht⟩ := heven
    refine ⟨ell * t, ?_⟩
    rw [ht]
    ring
  have hDN : ((ell * N : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
    have he : (ell : ℝ) ≤ N := by exact_mod_cast hellle
    push_cast
    nlinarith
  have hDpow : ((ell * N : ℕ) : ℝ) ^ (delta / 8) ≤ x := by
    calc
      _ ≤ ((N : ℝ) ^ 2) ^ (delta / 8) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hDN (by positivity)
      _ = (N : ℝ) ^ ((2 : ℝ) * (delta / 8)) :=
        (Real.rpow_natCast_mul hNpos.le 2 (delta / 8)).symm
      _ = x := by dsimp [x]; congr 1; ring
  have hxU : x ≤ (U : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hNone (by linarith : delta / 4 ≤ delta)).trans hU
  have hUlo : ((ell * N : ℕ) : ℝ) ^ (delta / 8) ≤ (U : ℝ) := hDpow.trans hxU
  have hXlo : ((ell * N : ℕ) : ℝ) ^ (delta / 8) ≤ (X : ℝ) :=
    hUlo.trans (by exact_mod_cast hUX)
  have hUhi : U ≤ ell * N := hUX.trans (hXN.trans hND)
  have hXhi : X ≤ ell * N := hXN.trans hND
  have hlog : L ≤ Real.log ((ell * N : ℕ) : ℝ) :=
    Real.log_le_log hNpos (by exact_mod_cast hND)
  have htransfer : C0 / Real.log ((ell * N : ℕ) : ℝ) ^ A ≤ E :=
    div_le_div_of_nonneg_left hC0.le (pow_pos hLpos A)
      (pow_le_pow_left₀ hLpos.le hlog A)
  have hbound (y : ℕ) (hylo : ((ell * N : ℕ) : ℝ) ^ (delta / 8) ≤ (y : ℝ))
      (hyhi : y ≤ ell * N) : |gyMassPartial y (ell * N)| ≤ E := by
    have hb := (hM (ell * N) (hNM.trans hND) y hylo hyhi hevenD).1
    have hb' : |gyMassPartial y (ell * N)| ≤ C0 / Real.log ((ell * N : ℕ) : ℝ) ^ A := by
      simpa only [Real.rpow_natCast] using hb
    exact hb'.trans htransfer
  rw [← lowProductPrimePowerPrefix_sub_eq_interval N ell k U X hUX]
  by_cases hsmall : (ell : ℝ) ≤ x
  · have hUelo := lowProduct_fourPrefix_lower_window delta hdelta N ell U
      (by omega) hell.pos hellle hU hsmall hxlarge
    have hXelo : ((ell * N : ℕ) : ℝ) ^ (delta / 8) ≤ ((X / ell : ℕ) : ℝ) :=
      hUelo.trans (by exact_mod_cast Nat.div_le_div_right hUX)
    have hfinite := lowProductPrimePowerPrefix_sub_abs_le N ell k U X hell hellN E
      (hbound X hXlo hXhi) (hbound U hUlo hUhi)
      (hbound (X / ell) hXelo ((Nat.div_le_self _ _).trans hXhi))
      (hbound (U / ell) hUelo ((Nat.div_le_self _ _).trans hUhi))
    apply hfinite.trans
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    calc
      4 * E = (4 * C0) / L ^ A := by dsimp [E]; ring
      _ ≤ C / L ^ A := div_le_div_of_nonneg_right
        (by dsimp [C]; have hexp := Real.exp_pos 1; linarith) (pow_nonneg hLpos.le A)
  · have hXe : |gyMassPartial (X / ell) (ell * N)| ≤ H :=
      lowProduct_gyMassPartial_abs_le N (ell * N) (X / ell)
        ((Nat.div_le_self _ _).trans hXN)
    have hUe : |gyMassPartial (U / ell) (ell * N)| ≤ H :=
      lowProduct_gyMassPartial_abs_le N (ell * N) (U / ell)
        ((Nat.div_le_self _ _).trans (hUX.trans hXN))
    have hfinite := lowProductPrimePowerPrefix_sub_abs_le_refined N ell k U X hell hellN E H
      (hbound X hXlo hXhi) (hbound U hUlo hUhi) hXe hUe
    have hxpos : 0 < x := Real.rpow_pos_of_pos hNpos _
    have hinv : 1 / (ell : ℝ) ≤ (N : ℝ) ^ (-(delta / 4)) := by
      have hle : 1 / (ell : ℝ) ≤ 1 / x :=
        div_le_div_of_nonneg_left (by norm_num) hxpos (le_of_not_ge hsmall)
      simpa only [x, Real.rpow_neg hNpos.le, one_div] using hle
    have htail' : (1 + L) ^ 2 * (N : ℝ) ^ (-(delta / 4)) ≤ 1 / L ^ A := by
      simpa only [Real.rpow_natCast] using htailN
    have hHdiv : H / (ell : ℝ) ≤ Real.exp 1 / L ^ A := by
      calc
        H / (ell : ℝ) = Real.exp 1 * ((1 + L) * (1 / (ell : ℝ))) := by dsimp [H]; ring
        _ ≤ Real.exp 1 * ((1 + L) * (N : ℝ) ^ (-(delta / 4))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hinv (by linarith)) (Real.exp_pos 1).le
        _ ≤ Real.exp 1 * ((1 + L) ^ 2 * (N : ℝ) ^ (-(delta / 4))) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hNpos.le _)
          nlinarith
        _ ≤ Real.exp 1 * (1 / L ^ A) := mul_le_mul_of_nonneg_left htail' (Real.exp_pos 1).le
        _ = _ := by ring
    apply hfinite.trans
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    calc
      2 * E + 2 * H / (ell : ℝ) = 2 * E + 2 * (H / (ell : ℝ)) := by ring
      _ ≤ 2 * E + 2 * (Real.exp 1 / L ^ A) := by linarith
      _ = (2 * C0 + 2 * Real.exp 1) / L ^ A := by dsimp [E]; ring
      _ ≤ C / L ^ A := div_le_div_of_nonneg_right
        (by dsimp [C]; linarith) (pow_nonneg hLpos.le A)


theorem lowProductCoefficient_center_regroup (N U V R : ℕ) :
    (∑ r ∈ (Finset.Icc 1 R).filter (fun r => r.Coprime N),
      lowProductCoefficient U V r / (r.totient : ℝ)) =
      ∑ e ∈ (Finset.Icc 1 R).filter (fun e => e.Coprime N ∧ V < e),
        ArithmeticFunction.vonMangoldt e *
          ∑ d ∈ (Finset.Ioc U (R / e)).filter (fun d => d.Coprime N),
            muR d / ((d * e).totient : ℝ) := by
  let f : ℕ → ℕ → ℝ := fun e d =>
    if (e * d).Coprime N ∧ U < d ∧ V < e then
      ArithmeticFunction.vonMangoldt e * (muR d / ((d * e).totient : ℝ)) else 0
  have hswap (r : ℕ) : lowProductCoefficient U V r =
      ∑ e ∈ r.divisors, if U < r / e ∧ V < e then
        muR (r / e) * ArithmeticFunction.vonMangoldt e else 0 := by
    unfold lowProductCoefficient
    calc
      _ = ∑ e ∈ r.divisors, if U < r / e ∧ V < r / (r / e) then
          muR (r / e) * ArithmeticFunction.vonMangoldt (r / (r / e)) else 0 :=
        (Nat.sum_div_divisors r _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e he
        rw [Nat.div_div_self (Nat.dvd_of_mem_divisors he) (Nat.ne_zero_of_mem_divisors he)]
  have hdivisor (r : ℕ) :
      (if r.Coprime N then lowProductCoefficient U V r / (r.totient : ℝ) else 0) =
        ∑ e ∈ r.divisors, f e (r / e) := by
    rw [hswap]
    by_cases hc : r.Coprime N
    · simp only [ite_eq_left hc, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e he
      have hprod : e * (r / e) = r := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he)
      have hprod' : (r / e) * e = r := by simpa [Nat.mul_comm] using hprod
      dsimp only [f]
      rw [hprod, hprod']
      by_cases hcut : U < r / e ∧ V < e
      · rw [ite_eq_left hcut, ite_eq_left ⟨hc, hcut⟩]
        ring
      · rw [ite_eq_right hcut, ite_eq_right (fun h => hcut h.2)]
        ring
    · simp only [ite_eq_right hc]
      symm
      apply Finset.sum_eq_zero
      intro e he
      have hprod : e * (r / e) = r := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he)
      simp [f, hprod, hc]
  have hinner (e : ℕ) : (∑ d ∈ Finset.Icc 1 (R / e), f e d) =
      if e.Coprime N ∧ V < e then ArithmeticFunction.vonMangoldt e *
        ∑ d ∈ (Finset.Ioc U (R / e)).filter (fun d => d.Coprime N),
          muR d / ((d * e).totient : ℝ) else 0 := by
    have hset : (Finset.Icc 1 (R / e)).filter (fun d => U < d) =
        Finset.Ioc U (R / e) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    by_cases heN : e.Coprime N
    · by_cases hV : V < e
      · rw [ite_eq_left ⟨heN, hV⟩]
        calc
          _ = ∑ d ∈ (Finset.Icc 1 (R / e)).filter (fun d => U < d),
              if d.Coprime N then
                ArithmeticFunction.vonMangoldt e * (muR d / ((d * e).totient : ℝ))
              else 0 := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro d hd
            by_cases hU : U < d
            · by_cases hdN : d.Coprime N
              · have hguard : (e * d).Coprime N ∧ U < d ∧ V < e :=
                  ⟨Nat.coprime_mul_iff_left.mpr ⟨heN, hdN⟩, hU, hV⟩
                simp only [f, ite_eq_left hguard, ite_eq_left hU, ite_eq_left hdN]
              · have hguard : ¬ ((e * d).Coprime N ∧ U < d ∧ V < e) :=
                  fun h => hdN (Nat.coprime_mul_iff_left.mp h.1).2
                simp only [f, ite_eq_right hguard, ite_eq_left hU, ite_eq_right hdN]
            · have hguard : ¬ ((e * d).Coprime N ∧ U < d ∧ V < e) :=
                fun h => hU h.2.1
              simp only [f, ite_eq_right hguard, ite_eq_right hU]
          _ = _ := by
            rw [hset, Finset.sum_filter, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro d hd
            by_cases hdN : d.Coprime N <;> simp [hdN]
      · simp only [hV, and_false, ite_false]
        apply Finset.sum_eq_zero
        intro d hd
        simp [f, hV]
    · simp only [heN, false_and, ite_false]
      apply Finset.sum_eq_zero
      intro d hd
      simp [f, Nat.coprime_mul_iff_left, heN]
  rw [Finset.sum_filter]
  simp_rw [hdivisor]
  rw [sum_Icc_divisors_eq_hyperbola R f]
  simp_rw [hinner]
  rw [Finset.sum_filter]

/-- Finite transfer from the actual prime-power interval bounds to the
complete low-product center.  Vanishing Mangoldt coefficients require no
interval hypothesis. -/
theorem lowProductCoefficient_center_abs_le_of_interval_bound
    (N U V R : ℕ) (hRN : R ≤ N) (B : ℝ) (hB : 0 ≤ B)
    (hinterval : ∀ e ∈ Finset.Icc 1 R, e.Coprime N → V < e →
      ArithmeticFunction.vonMangoldt e ≠ 0 →
      |∑ d ∈ (Finset.Ioc U (R / e)).filter (fun d => d.Coprime N),
        muR d / ((d * e).totient : ℝ)| ≤ B / (e.totient : ℝ)) :
    |∑ r ∈ (Finset.Icc 1 R).filter (fun r => r.Coprime N),
      lowProductCoefficient U V r / (r.totient : ℝ)| ≤
      B * Real.log (N : ℝ) * Real.exp 1 * (1 + Real.log (N : ℝ)) := by
  let S : Finset ℕ := (Finset.Icc 1 R).filter (fun e => e.Coprime N ∧ V < e)
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hBL : 0 ≤ B * Real.log (N : ℝ) := mul_nonneg hB hL
  have hS : S ⊆ Finset.Icc 1 N := by
    intro e he
    obtain ⟨herange, _⟩ := Finset.mem_filter.mp he
    obtain ⟨he1, heR⟩ := Finset.mem_Icc.mp herange
    exact Finset.mem_Icc.mpr ⟨he1, heR.trans hRN⟩
  have hterm : ∀ e ∈ S,
      |ArithmeticFunction.vonMangoldt e *
        ∑ d ∈ (Finset.Ioc U (R / e)).filter (fun d => d.Coprime N),
          muR d / ((d * e).totient : ℝ)| ≤
        (B * Real.log (N : ℝ)) * (1 / (e.totient : ℝ)) := by
    intro e he
    obtain ⟨herange, heN, hV⟩ := Finset.mem_filter.mp he
    have hePos : 0 < e := (Finset.mem_Icc.mp herange).1
    have heNle : e ≤ N := (Finset.mem_Icc.mp herange).2.trans hRN
    have hLambda : 0 ≤ ArithmeticFunction.vonMangoldt e :=
      ArithmeticFunction.vonMangoldt_nonneg
    have hLambdaLog : ArithmeticFunction.vonMangoldt e ≤ Real.log (N : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hePos) (by exact_mod_cast heNle))
    by_cases hzero : ArithmeticFunction.vonMangoldt e = 0
    · simp only [hzero, zero_mul, abs_zero]
      positivity
    · rw [abs_mul, abs_of_nonneg hLambda]
      calc
        _ ≤ ArithmeticFunction.vonMangoldt e * (B / (e.totient : ℝ)) :=
          mul_le_mul_of_nonneg_left (hinterval e herange heN hV hzero) hLambda
        _ = (B * ArithmeticFunction.vonMangoldt e) * (1 / (e.totient : ℝ)) := by ring
        _ ≤ (B * Real.log (N : ℝ)) * (1 / (e.totient : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLambdaLog hB)
            (by positivity)
  rw [lowProductCoefficient_center_regroup]
  calc
    _ ≤ ∑ e ∈ S, |ArithmeticFunction.vonMangoldt e *
        ∑ d ∈ (Finset.Ioc U (R / e)).filter (fun d => d.Coprime N),
          muR d / ((d * e).totient : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ S, (B * Real.log (N : ℝ)) * (1 / (e.totient : ℝ)) :=
      Finset.sum_le_sum hterm
    _ = (B * Real.log (N : ℝ)) * ∑ e ∈ S, 1 / (e.totient : ℝ) := by
      rw [Finset.mul_sum]
    _ ≤ (B * Real.log (N : ℝ)) * ∑ e ∈ Finset.Icc 1 N, 1 / (e.totient : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hBL
      apply Finset.sum_le_sum_of_subset_of_nonneg hS
      intro e he hnot
      positivity
    _ ≤ (B * Real.log (N : ℝ)) * (Real.exp 1 * (1 + Real.log (N : ℝ))) :=
      mul_le_mul_of_nonneg_left (paper_sum_reciprocal_totient_le_exp_one N) hBL
    _ = _ := by ring


/-- The complete signed arithmetic coefficient of the low-product center. -/
def lowProductCenterCoefficient (N U V R : ℕ) : ℝ :=
  ∑ r ∈ (Finset.Icc 1 R).filter (fun r => r.Coprime N),
    lowProductCoefficient U V r / (r.totient : ℝ)

/-- Uniform cancellation of the complete actual coefficient.  The requested
precision fixes the GY precision before any of the moving endpoints are read. -/
theorem lowProductCenterCoefficient_log_precision (delta : ℝ)
    (hdelta : 0 < delta) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, Even N →
      ∀ U V R : ℕ, R ≤ N → (N : ℝ) ^ delta ≤ (U : ℝ) →
        |lowProductCenterCoefficient N U V R| ≤ C / (Real.log (N : ℝ)) ^ A := by
  obtain ⟨C0, hC0, hPP⟩ :=
    lowProductPrimePowerInterval_uniform_log_precision delta hdelta (A + 2)
  have hloginf : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨2 * Real.exp 1 * C0, by positivity, ?_⟩
  filter_upwards [hPP, hloginf.eventually_ge_atTop 1] with N hNPP hLone
  intro heven U V R hRN hU
  let L : ℝ := Real.log (N : ℝ)
  let B : ℝ := C0 / L ^ (A + 2)
  have hLpos : 0 < L := by dsimp [L]; linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hinterval : ∀ e ∈ Finset.Icc 1 R, e.Coprime N → V < e →
      ArithmeticFunction.vonMangoldt e ≠ 0 →
      |∑ d ∈ (Finset.Ioc U (R / e)).filter (fun d => d.Coprime N),
        muR d / ((d * e).totient : ℝ)| ≤ B / (e.totient : ℝ) := by
    intro e he heN hVe hLambda
    by_cases hUX : U ≤ R / e
    · obtain ⟨ell, k, hell, hk, hpow⟩ :=
        (isPrimePow_nat_iff e).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hLambda)
      have helle : ell ∣ e := by
        rw [← hpow]
        exact dvd_pow_self ell hk.ne'
      have hellN : ell.Coprime N := Nat.Coprime.of_dvd_left helle heN
      have hele : ell ≤ e := Nat.le_of_dvd (Finset.mem_Icc.mp he).1 helle
      have hellle : ell ≤ N := hele.trans ((Finset.mem_Icc.mp he).2.trans hRN)
      have hXle : R / e ≤ N := (Nat.div_le_self _ _).trans hRN
      have hpow' : ell ^ (k - 1 + 1) = e := by
        simpa only [Nat.sub_add_cancel hk] using hpow
      have hbound := hNPP heven ell (k - 1) U (R / e)
        hell hellN hellle hUX hXle hU
      simpa only [hpow'] using hbound
    · have hemp : Finset.Ioc U (R / e) = ∅ :=
        Finset.Ioc_eq_empty_of_le (by omega)
      simp only [hemp, Finset.filter_empty, Finset.sum_empty, abs_zero]
      exact div_nonneg hB (Nat.cast_nonneg _)
  have hfinite := lowProductCoefficient_center_abs_le_of_interval_bound N U V R hRN B hB hinterval
  unfold lowProductCenterCoefficient
  calc
    _ ≤ B * L * Real.exp 1 * (1 + L) := hfinite
    _ ≤ (B * L * Real.exp 1) * (2 * L) :=
      mul_le_mul_of_nonneg_left (by dsimp [L]; linarith) (by positivity)
    _ = (2 * Real.exp 1 * C0) / L ^ A := by
      dsimp [B]
      rw [pow_add]
      field_simp [hLpos.ne']

#print axioms lowProductCenterCoefficient_log_precision

#print axioms lowProductPrimePowerInterval_uniform_log_precision
#print axioms lowProductCoefficient_center_regroup
#print axioms lowProductCoefficient_center_abs_le_of_interval_bound
end GoldbachChowla.TypeIIDefects
