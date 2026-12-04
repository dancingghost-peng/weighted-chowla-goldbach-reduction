import TypeIIDefects.ActualTypeII

/-!
# Exact low/high product split of the actual finite Type II kernel

The new cutoff is on `d * e`, with `e` a genuine divisor of `v` in the
truncated Mangoldt sum. The high coefficient generally depends on both
Vaughan variables. No analytic payout or residual cancellation is asserted.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.TypeIIDefects

def lowProductMangoldt (V R d v : ℕ) : ℝ :=
  ∑ e ∈ v.divisors, if V < e ∧ d * e ≤ R then ArithmeticFunction.vonMangoldt e else 0

def highProductMangoldt (V R d v : ℕ) : ℝ :=
  ∑ e ∈ v.divisors, if V < e ∧ R < d * e then ArithmeticFunction.vonMangoldt e else 0

theorem lowProductMangoldt_nonneg (V R d v : ℕ) : 0 ≤ lowProductMangoldt V R d v := by
  apply Finset.sum_nonneg
  intro e he
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

theorem highProductMangoldt_nonneg (V R d v : ℕ) : 0 ≤ highProductMangoldt V R d v := by
  apply Finset.sum_nonneg
  intro e he
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

theorem lowProductMangoldt_add_highProductMangoldt (V R d v : ℕ) :
    lowProductMangoldt V R d v + highProductMangoldt V R d v = truncatedMangoldt V v := by
  unfold lowProductMangoldt highProductMangoldt truncatedMangoldt
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hV : V < e <;> by_cases hR : d * e ≤ R <;> simp_all

theorem highProductMangoldt_le_truncatedMangoldt (V R d v : ℕ) :
    highProductMangoldt V R d v ≤ truncatedMangoldt V v := by
  have hsum := lowProductMangoldt_add_highProductMangoldt V R d v
  have hlow := lowProductMangoldt_nonneg V R d v
  linarith

theorem lowProductMangoldt_le_truncatedMangoldt (V R d v : ℕ) :
    lowProductMangoldt V R d v ≤ truncatedMangoldt V v := by
  have hsum := lowProductMangoldt_add_highProductMangoldt V R d v
  have hhigh := highProductMangoldt_nonneg V R d v
  linarith

theorem highProductMangoldt_le_log (V R d v : ℕ) :
    highProductMangoldt V R d v ≤ Real.log (v : ℝ) :=
  (highProductMangoldt_le_truncatedMangoldt V R d v).trans (truncatedMangoldt_le_log V v)

/-- On an untouched cell the original independent column coefficient is recovered.
In general, the high-product coefficient must retain its dependence on `d`. -/
theorem highProductMangoldt_eq_truncatedMangoldt_of_vacuous (V R d v : ℕ)
    (hR : R < d * V) : highProductMangoldt V R d v = truncatedMangoldt V v := by
  unfold highProductMangoldt truncatedMangoldt
  apply Finset.sum_congr rfl
  intro e he
  by_cases hV : V < e
  · have hRe : R < d * e :=
      lt_of_lt_of_le hR (Nat.mul_le_mul_left d (Nat.le_of_lt hV))
    simp [hV, hRe]
  · simp [hV]

theorem lowProductMangoldt_eq_zero_of_vacuous (V R d v : ℕ)
    (hR : R < d * V) : lowProductMangoldt V R d v = 0 := by
  have hsum := lowProductMangoldt_add_highProductMangoldt V R d v
  rw [highProductMangoldt_eq_truncatedMangoldt_of_vacuous V R d v hR] at hsum
  linarith

def lowProductRawTypeIIEntry (s : Shell) (N p V R d v : ℕ) : ℝ :=
  (lowProductMangoldt V R d v / Real.log ((d * v : ℕ) : ℝ)) *
    actualSource s N (N - p * d * v)

def highProductRawTypeIIEntry (s : Shell) (N p V R d v : ℕ) : ℝ :=
  (highProductMangoldt V R d v / Real.log ((d * v : ℕ) : ℝ)) *
    actualSource s N (N - p * d * v)

theorem rawTypeIIEntry_eq_low_add_high (s : Shell) (N p V R d v : ℕ) :
    rawTypeIIEntry s N p V d v = lowProductRawTypeIIEntry s N p V R d v +
      highProductRawTypeIIEntry s N p V R d v := by
  unfold rawTypeIIEntry lowProductRawTypeIIEntry highProductRawTypeIIEntry
  rw [← lowProductMangoldt_add_highProductMangoldt V R d v]
  ring

theorem highProductRawTypeIIEntry_eq_raw_of_vacuous (s : Shell) (N p V R d v : ℕ)
    (hR : R < d * V) :
    highProductRawTypeIIEntry s N p V R d v = rawTypeIIEntry s N p V d v := by
  simp only [highProductRawTypeIIEntry, rawTypeIIEntry,
    highProductMangoldt_eq_truncatedMangoldt_of_vacuous V R d v hR]

theorem highProductRawTypeIIEntry_abs_le_raw (s : Shell) (N p V R d v : ℕ) :
    |highProductRawTypeIIEntry s N p V R d v| ≤ |rawTypeIIEntry s N p V d v| := by
  have hlog : 0 ≤ Real.log ((d * v : ℕ) : ℝ) := Real.log_natCast_nonneg (d * v)
  have hhigh : 0 ≤ highProductMangoldt V R d v / Real.log ((d * v : ℕ) : ℝ) :=
    div_nonneg (highProductMangoldt_nonneg V R d v) hlog
  unfold highProductRawTypeIIEntry rawTypeIIEntry
  rw [abs_mul, abs_mul, abs_of_nonneg hhigh,
    abs_of_nonneg (truncatedMangoldt_div_log_nonneg V d v)]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (highProductMangoldt_le_truncatedMangoldt V R d v) hlog)
    (abs_nonneg _)

theorem highProductRawTypeIIEntry_nonzero_raw (s : Shell) (N p V R d v : ℕ)
    (h : highProductRawTypeIIEntry s N p V R d v ≠ 0) :
    rawTypeIIEntry s N p V d v ≠ 0 := by
  intro hz
  have hbound := highProductRawTypeIIEntry_abs_le_raw s N p V R d v
  rw [hz, abs_zero] at hbound
  exact h (abs_eq_zero.mp (le_antisymm hbound (abs_nonneg _)))

def highProductTypeIISupport (s : Shell) (N p V R : ℕ) (ds vs : Finset ℕ) :
    Finset (ℕ × ℕ) :=
  (TypeIIBox ds vs).filter fun z => highProductRawTypeIIEntry s N p V R z.1 z.2 ≠ 0

theorem highProductTypeIISupport_subset_actual (s : Shell) (N p V R : ℕ)
    (ds vs : Finset ℕ) :
    highProductTypeIISupport s N p V R ds vs ⊆ actualTypeIISupport s N p V ds vs := by
  intro z hz
  obtain ⟨hzbox, hzne⟩ := Finset.mem_filter.mp hz
  apply (mem_actualTypeIISupport s N p V ds vs z).mpr
  exact ⟨hzbox, highProductRawTypeIIEntry_nonzero_raw s N p V R z.1 z.2 hzne⟩

def lowProductSignedTypeIIInner (s : Shell) (N p V R : ℕ) (ds vs : Finset ℕ) : ℝ :=
  ∑ z ∈ TypeIIBox ds vs, muR z.1 * lowProductRawTypeIIEntry s N p V R z.1 z.2

def highProductSignedTypeIIInner (s : Shell) (N p V R : ℕ) (ds vs : Finset ℕ) : ℝ :=
  ∑ z ∈ TypeIIBox ds vs, muR z.1 * highProductRawTypeIIEntry s N p V R z.1 z.2

theorem actualSignedTypeIIInner_eq_low_add_high (s : Shell) (N p V R : ℕ)
    (ds vs : Finset ℕ) :
    actualSignedTypeIIInner s N p V ds vs =
      lowProductSignedTypeIIInner s N p V R ds vs +
        highProductSignedTypeIIInner s N p V R ds vs := by
  unfold actualSignedTypeIIInner lowProductSignedTypeIIInner highProductSignedTypeIIInner
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  rw [rawTypeIIEntry_eq_low_add_high s N p V R z.1 z.2]
  ring

def lowProductSignedTypeIIBox (s : Shell) (N V R : ℕ)
    (ps ds vs : Finset ℕ) : ℝ :=
  (∑ p ∈ ps, Real.log (p : ℝ) * lowProductSignedTypeIIInner s N p V R ds vs) /
    Real.log (N : ℝ)

def highProductSignedTypeIIBox (s : Shell) (N V R : ℕ)
    (ps ds vs : Finset ℕ) : ℝ :=
  (∑ p ∈ ps, Real.log (p : ℝ) * highProductSignedTypeIIInner s N p V R ds vs) /
    Real.log (N : ℝ)

/-- An exact finite split, with all outer weights and the actual signed source.
No claim that either summand is asymptotically small is made here. -/
theorem actualSignedTypeIIBox_eq_low_add_high (s : Shell) (N V R : ℕ)
    (ps ds vs : Finset ℕ) :
    actualSignedTypeIIBox s N V ps ds vs =
      lowProductSignedTypeIIBox s N V R ps ds vs +
        highProductSignedTypeIIBox s N V R ps ds vs := by
  unfold actualSignedTypeIIBox lowProductSignedTypeIIBox highProductSignedTypeIIBox
  simp_rw [actualSignedTypeIIInner_eq_low_add_high s N _ V R ds vs,
    mul_add, Finset.sum_add_distrib, add_div]

#print axioms lowProductMangoldt_add_highProductMangoldt
#print axioms highProductMangoldt_eq_truncatedMangoldt_of_vacuous
#print axioms highProductRawTypeIIEntry_abs_le_raw
#print axioms highProductTypeIISupport_subset_actual
#print axioms actualSignedTypeIIBox_eq_low_add_high

end GoldbachChowla.TypeIIDefects
