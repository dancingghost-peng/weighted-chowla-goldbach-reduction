import TypeIIDefects.HighProductKernel
import TypeIIDefects.RoughCoefficient
import GoldbachChowla.Analytic.CommonGcdPartition
import GoldbachChowla.Analytic.CenterCoefficient

/-!
# Finite signed regrouping of the genuine low-product strip

The coefficient below retains the actual Moebius and von Mangoldt values.
All divisor regroupings are exact. No analytic cancellation is asserted.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.TypeIIDefects

def lowProductCoefficient (U V r : ℕ) : ℝ :=
  ∑ d ∈ r.divisors, if U < d ∧ V < r / d then
    muR d * ArithmeticFunction.vonMangoldt (r / d) else 0

theorem lowProductCoefficient_abs_le_log (U V r : ℕ) :
    |lowProductCoefficient U V r| ≤ Real.log (r : ℝ) := by
  unfold lowProductCoefficient
  calc
    _ ≤ ∑ d ∈ r.divisors, |if U < d ∧ V < r / d then
        muR d * ArithmeticFunction.vonMangoldt (r / d) else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ r.divisors, ArithmeticFunction.vonMangoldt (r / d) := by
      apply Finset.sum_le_sum
      intro d hd
      by_cases hcut : U < d ∧ V < r / d
      · simp only [ite_eq_left hcut, abs_mul,
          abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := r / d))]
        simpa using mul_le_mul_of_nonneg_right (muR_abs_le_one d)
          (ArithmeticFunction.vonMangoldt_nonneg (n := r / d))
      · simp only [ite_eq_right hcut, abs_zero]
        exact ArithmeticFunction.vonMangoldt_nonneg
    _ = _ := by rw [Nat.sum_div_divisors, ArithmeticFunction.vonMangoldt_sum]

/-- Reassociate the complete finite triples `d * e * w = q` by `r = d * e`.
The arbitrary function of the first two factors is retained literally. -/
theorem sum_divisors_reassociate (q : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ d ∈ q.divisors, ∑ e ∈ (q / d).divisors, f d e) =
      ∑ r ∈ q.divisors, ∑ d ∈ r.divisors, f d (r / d) := by
  rw [← Finset.sum_sigma (s := q.divisors) (t := fun d => (q / d).divisors)
    (f := fun x => f x.1 x.2)]
  rw [← Finset.sum_sigma (s := q.divisors) (t := fun r => r.divisors)
    (f := fun x => f x.2 (x.1 / x.2))]
  apply Finset.sum_bij (i := fun x _ => (⟨x.1 * x.2, x.1⟩ : Σ _ : ℕ, ℕ))
  · intro x hx
    obtain ⟨hd, he⟩ := Finset.mem_sigma.mp hx
    have hdq := Nat.dvd_of_mem_divisors hd
    have hq0 := Nat.ne_zero_of_mem_divisors hd
    have hdeq : x.1 * x.2 ∣ q := by
      simpa [Nat.mul_comm] using
        (Nat.dvd_div_iff_mul_dvd hdq).mp (Nat.dvd_of_mem_divisors he)
    have hde0 : x.1 * x.2 ≠ 0 :=
      mul_ne_zero (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))
        (Nat.ne_of_gt (Nat.pos_of_mem_divisors he))
    exact Finset.mem_sigma.mpr
      ⟨Nat.mem_divisors.mpr ⟨hdeq, hq0⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_right x.1 x.2, hde0⟩⟩
  · intro x hx y hy heq
    have hfirst : x.1 = y.1 := congrArg Sigma.snd heq
    have hmul : x.1 * x.2 = y.1 * y.2 := congrArg Sigma.fst heq
    have hxpos : 0 < x.1 := Nat.pos_of_mem_divisors (Finset.mem_sigma.mp hx).1
    have hsecond : x.2 = y.2 := by
      rw [← hfirst] at hmul
      exact Nat.eq_of_mul_eq_mul_left hxpos hmul
    exact Sigma.ext hfirst (heq_of_eq hsecond)
  · intro y hy
    obtain ⟨hr, hd⟩ := Finset.mem_sigma.mp hy
    have hrq := Nat.dvd_of_mem_divisors hr
    have hdr := Nat.dvd_of_mem_divisors hd
    have hdq : y.2 ∣ q := dvd_trans hdr hrq
    have hq0 := Nat.ne_zero_of_mem_divisors hr
    have hdpos : 0 < y.2 := Nat.pos_of_mem_divisors hd
    have hquotq : y.1 / y.2 ∣ q / y.2 := Nat.div_dvd_div hdr hrq
    have hquot0 : q / y.2 ≠ 0 := Nat.ne_of_gt
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hdq) hdpos)
    refine ⟨⟨y.2, y.1 / y.2⟩, Finset.mem_sigma.mpr
      ⟨Nat.mem_divisors.mpr ⟨hdq, hq0⟩,
        Nat.mem_divisors.mpr ⟨hquotq, hquot0⟩⟩, ?_⟩
    simp only [Nat.mul_div_cancel' hdr]
  · intro x hx
    have hdpos : 0 < x.1 := Nat.pos_of_mem_divisors (Finset.mem_sigma.mp hx).1
    simp only [Nat.mul_div_cancel_left _ hdpos]

def lowProductQuotientCoefficient (U V R q : ℕ) : ℝ :=
  ∑ d ∈ q.divisors, if U < d then muR d * lowProductMangoldt V R d (q / d) else 0

theorem lowProductQuotientCoefficient_eq_divisor_sum (U V R q : ℕ) :
    lowProductQuotientCoefficient U V R q =
      ∑ r ∈ q.divisors, if r ≤ R then lowProductCoefficient U V r else 0 := by
  have hexpand : lowProductQuotientCoefficient U V R q =
      ∑ d ∈ q.divisors, ∑ e ∈ (q / d).divisors,
        if U < d ∧ V < e ∧ d * e ≤ R then
          muR d * ArithmeticFunction.vonMangoldt e else 0 := by
    unfold lowProductQuotientCoefficient lowProductMangoldt
    apply Finset.sum_congr rfl
    intro d hd
    by_cases hU : U < d
    · rw [ite_eq_left hU, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      by_cases hcut : V < e ∧ d * e ≤ R <;> simp_all
    · simp [hU]
  rw [hexpand, sum_divisors_reassociate]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hR : r ≤ R
  · simp only [ite_eq_left hR, lowProductCoefficient]
    apply Finset.sum_congr rfl
    intro d hd
    have hprod : d * (r / d) = r := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    simp [hprod, hR]
  · simp only [ite_eq_right hR]
    apply Finset.sum_eq_zero
    intro d hd
    have hprod : d * (r / d) = r := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    simp [hprod, hR]

def lowProductDivisorActualSum (s : Shell) (N p U V R q : ℕ) : ℝ :=
  ∑ d ∈ q.divisors, if U < d then
    muR d * lowProductRawTypeIIEntry s N p V R d (q / d) else 0

theorem lowProductDivisorActualSum_eq_coefficient (s : Shell) (N p U V R q : ℕ) :
    lowProductDivisorActualSum s N p U V R q =
      (lowProductQuotientCoefficient U V R q / Real.log (q : ℝ)) *
        actualSource s N (N - p * q) := by
  unfold lowProductDivisorActualSum lowProductQuotientCoefficient
  rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hU : U < d
  · simp only [ite_eq_left hU]
    have hprod : d * (q / d) = q := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hp : p * d * (q / d) = p * q := by rw [Nat.mul_assoc, hprod]
    simp only [lowProductRawTypeIIEntry, hprod, hp]
    ring
  · simp [hU]

/-- The finite Dirichlet hyperbola change `q = r * w`, with no asymptotic
extension and no restriction lost at the inclusive endpoint. -/
theorem sum_Icc_divisors_eq_hyperbola (Q : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ q.divisors, f r (q / r)) =
      ∑ r ∈ Finset.Icc 1 Q, ∑ w ∈ Finset.Icc 1 (Q / r), f r w := by
  rw [← Finset.sum_sigma (s := Finset.Icc 1 Q) (t := fun q => q.divisors)
    (f := fun x => f x.2 (x.1 / x.2))]
  rw [← Finset.sum_sigma (s := Finset.Icc 1 Q) (t := fun r => Finset.Icc 1 (Q / r))
    (f := fun x => f x.1 x.2)]
  apply Finset.sum_bij (i := fun x _ => (⟨x.2, x.1 / x.2⟩ : Σ _ : ℕ, ℕ))
  · intro x hx
    obtain ⟨hq, hr⟩ := Finset.mem_sigma.mp hx
    have hqpos := (Finset.mem_Icc.mp hq).1
    have hqQ := (Finset.mem_Icc.mp hq).2
    have hrpos := Nat.pos_of_mem_divisors hr
    have hrq := Nat.dvd_of_mem_divisors hr
    have hrle := Nat.divisor_le hr
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_Icc.mpr ⟨hrpos, hrle.trans hqQ⟩,
        Finset.mem_Icc.mpr ⟨Nat.div_pos hrle hrpos, Nat.div_le_div_right hqQ⟩⟩
  · intro x hx y hy heq
    have hr : x.2 = y.2 := congrArg Sigma.fst heq
    have hw : x.1 / x.2 = y.1 / y.2 := congrArg Sigma.snd heq
    have hxdiv := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx).2
    have hydiv := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hy).2
    have hq : x.1 = y.1 := by
      calc
        x.1 = x.2 * (x.1 / x.2) := (Nat.mul_div_cancel' hxdiv).symm
        _ = y.2 * (y.1 / y.2) := by rw [hw, hr]
        _ = y.1 := Nat.mul_div_cancel' hydiv
    exact Sigma.ext hq (heq_of_eq hr)
  · intro y hy
    obtain ⟨hr, hw⟩ := Finset.mem_sigma.mp hy
    have hrpos := (Finset.mem_Icc.mp hr).1
    have hwpos := (Finset.mem_Icc.mp hw).1
    have hprodQ : y.1 * y.2 ≤ Q := by
      have h := (Nat.le_div_iff_mul_le hrpos).mp (Finset.mem_Icc.mp hw).2
      simpa [Nat.mul_comm] using h
    have hprodpos : 0 < y.1 * y.2 := Nat.mul_pos hrpos hwpos
    refine ⟨⟨y.1 * y.2, y.1⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_Icc.mpr ⟨hprodpos, hprodQ⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_right y.1 y.2, Nat.ne_of_gt hprodpos⟩⟩, ?_⟩
    simp only [Nat.mul_div_cancel_left _ hrpos]
  · intro x hx
    rfl

/-- The complete finite quotient sum is regrouped by `r=d*e`, while `w`
remains free. This is the actual old source, not a chosen subsource. -/
theorem sum_lowProductDivisorActualSum_eq_hyperbola (s : Shell) (N p U V R Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, lowProductDivisorActualSum s N p U V R q) =
      ∑ r ∈ Finset.Icc 1 Q, if r ≤ R then lowProductCoefficient U V r *
        (∑ w ∈ Finset.Icc 1 (Q / r),
          actualSource s N (N - p * r * w) / Real.log ((r * w : ℕ) : ℝ)) else 0 := by
  have hq : ∀ q : ℕ, lowProductDivisorActualSum s N p U V R q =
      ∑ r ∈ q.divisors, if r ≤ R then
        lowProductCoefficient U V r *
          (actualSource s N (N - p * q) / Real.log (q : ℝ)) else 0 := by
    intro q
    rw [lowProductDivisorActualSum_eq_coefficient,
      lowProductQuotientCoefficient_eq_divisor_sum]
    rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r hr
    by_cases hR : r ≤ R <;> simp [hR] <;> ring
  simp_rw [hq]
  have hreassoc := sum_Icc_divisors_eq_hyperbola Q (fun r w =>
    if r ≤ R then lowProductCoefficient U V r *
      (actualSource s N (N - p * r * w) / Real.log ((r * w : ℕ) : ℝ)) else 0)
  have hleft : (∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ q.divisors,
      if r ≤ R then lowProductCoefficient U V r *
        (actualSource s N (N - p * q) / Real.log (q : ℝ)) else 0) =
      ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ q.divisors,
        if r ≤ R then lowProductCoefficient U V r *
          (actualSource s N (N - p * r * (q / r)) /
            Real.log ((r * (q / r) : ℕ) : ℝ)) else 0 := by
    apply Finset.sum_congr rfl
    intro q hqmem
    apply Finset.sum_congr rfl
    intro r hr
    have hprod := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hr)
    simp only [Nat.mul_assoc, hprod]
  rw [hleft, hreassoc]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hR : r ≤ R
  · simp only [ite_eq_left hR, Finset.mul_sum]
  · simp [hR]

/-- A prime shared by the two factors changes the inverse totient.  The
correction is retained even when the source has already enforced its unit. -/
theorem lowProduct_inv_totient_prime_mul (p r : ℕ) (hp : p.Prime) (hr : 0 < r) :
    (1 : ℝ) / ((p * r).totient : ℝ) =
      1 / (((p - 1 : ℕ) : ℝ) * r.totient) -
        (if p ∣ r then 1 / ((p : ℝ) * ((p - 1 : ℕ) : ℝ) * r.totient) else 0) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (((p - 1 : ℕ) : ℝ)) ≠ 0 := by
    exact_mod_cast (show p - 1 ≠ 0 by omega)
  have hrR : (r.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hr).ne'
  by_cases hd : p ∣ r
  · rw [Nat.totient_mul_of_prime_of_dvd hp hd, if_pos hd]
    push_cast
    have hpcast : (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show p = p - 1 + 1 by omega)
    field_simp
    nlinarith only [hpcast]
  · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd, if_neg hd]
    push_cast
    ring

/-- The exact prefix that occurs after expanding the Mangoldt prime powers. -/
def lowProductPrimePowerPrefix (N ell k X : ℕ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 X).filter (fun d => d.Coprime N),
    muR d / ((d * ell ^ (k + 1)).totient : ℝ)

/-- Split the genuine prefix by whether `ell` divides its Moebius factor.
There is a second prefix at the literal natural quotient `X / ell`; it must
not be dropped when invoking uniform GY cancellation. -/
theorem lowProductPrimePowerPrefix_eq_gy (N ell k X : ℕ)
    (hell : ell.Prime) (hellN : ell.Coprime N) :
    lowProductPrimePowerPrefix N ell k X =
      (gyMassPartial X (ell * N) -
        (1 / (ell : ℝ)) * gyMassPartial (X / ell) (ell * N)) /
          ((ell ^ (k + 1)).totient : ℝ) := by
  have hmu1 : muR 1 = 1 := by simp [muR]
  have hmuell : muR ell = -1 := by
    simp [muR, ArithmeticFunction.moebius_apply_prime hell]
  have hleft : lowProductPrimePowerPrefix N ell k X =
      ∑ d ∈ Finset.Icc 1 X, muR d *
        (if d.Coprime N then 1 / ((d * ell ^ (k + 1)).totient : ℝ) else 0) := by
    unfold lowProductPrimePowerPrefix
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases hc : d.Coprime N <;> simp [hc, div_eq_mul_inv]
  rw [hleft, muR_sum_gcd_partition ell X hell.pos,
    hell.divisors, Finset.sum_pair (Ne.symm hell.ne_one)]
  simp only [hmu1, hmuell, one_mul, Nat.div_one]
  have hright :
      (gyMassPartial X (ell * N) -
        (1 / (ell : ℝ)) * gyMassPartial (X / ell) (ell * N)) /
          ((ell ^ (k + 1)).totient : ℝ) =
      gyMassPartial X (ell * N) / ((ell ^ (k + 1)).totient : ℝ) +
        (-(1 / (ell : ℝ)) * gyMassPartial (X / ell) (ell * N) /
          ((ell ^ (k + 1)).totient : ℝ)) := by ring
  rw [hright]
  apply congrArg₂ (· + ·)
  · unfold gyMassPartial gyUnitDivisors
    simp only [Finset.sum_filter, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u hu
    by_cases hcop : u.Coprime ell
    · have htot := Nat.totient_mul (hcop.pow_right (k + 1))
      by_cases huN : u.Coprime N
      · have hunit : u.Coprime (ell * N) :=
          Nat.coprime_mul_iff_right.mpr ⟨hcop, huN⟩
        simp only [if_pos hcop, if_pos huN, if_pos hunit, htot, Nat.cast_mul,
          mul_inv]
        ring
      · have hunit : ¬ u.Coprime (ell * N) :=
          fun h => huN (Nat.coprime_mul_iff_right.mp h).2
        simp [hcop, huN, hunit]
    · have hunit : ¬ u.Coprime (ell * N) :=
        fun h => hcop (Nat.coprime_mul_iff_right.mp h).1
      simp [hcop, hunit]
  · unfold gyMassPartial gyUnitDivisors
    simp only [Finset.sum_filter, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    by_cases hcop : u.Coprime ell
    · have hd : ell ∣ u * ell ^ (k + 1) := by
        refine ⟨u * ell ^ k, ?_⟩
        rw [pow_succ]
        ring
      have htot : ((ell * u) * ell ^ (k + 1)).totient =
          ell * (u.totient * (ell ^ (k + 1)).totient) := by
        rw [show (ell * u) * ell ^ (k + 1) = ell * (u * ell ^ (k + 1)) by ring,
          Nat.totient_mul_of_prime_of_dvd hell hd,
          Nat.totient_mul (hcop.pow_right (k + 1))]
      by_cases huN : u.Coprime N
      · have hunit : u.Coprime (ell * N) :=
          Nat.coprime_mul_iff_right.mpr ⟨hcop, huN⟩
        have hprod : (ell * u).Coprime N :=
          Nat.coprime_mul_iff_left.mpr ⟨hellN, huN⟩
        simp only [if_pos hcop, if_pos hprod, if_pos hunit, htot, Nat.cast_mul,
          mul_inv, neg_mul, one_mul]
        ring
      · have hunit : ¬ u.Coprime (ell * N) :=
          fun h => huN (Nat.coprime_mul_iff_right.mp h).2
        have hprod : ¬ (ell * u).Coprime N :=
          fun h => huN (Nat.coprime_mul_iff_left.mp h).2
        simp [hcop, hprod, hunit]
    · have hunit : ¬ u.Coprime (ell * N) :=
        fun h => hcop (Nat.coprime_mul_iff_right.mp h).1
      simp [hcop, hunit]

#print axioms lowProduct_inv_totient_prime_mul
#print axioms lowProductPrimePowerPrefix_eq_gy
#print axioms lowProductCoefficient_abs_le_log
#print axioms sum_divisors_reassociate
#print axioms lowProductQuotientCoefficient_eq_divisor_sum
#print axioms lowProductDivisorActualSum_eq_coefficient
#print axioms sum_lowProductDivisorActualSum_eq_hyperbola

end GoldbachChowla.TypeIIDefects
