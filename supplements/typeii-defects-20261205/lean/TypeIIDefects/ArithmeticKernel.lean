import GoldbachChowla.Source.SmallFactorCancellation
import GoldbachChowla.Source.NormalizationBridge
import GoldbachChowla.Basic.Arithmetic

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.TypeIIDefects

/-- The genuine truncated von Mangoldt divisor sum; no new primality or
squarefreeness condition is imposed on the Vaughan variables. -/
def truncatedMangoldt (V v : ℕ) : ℝ :=
  ∑ e ∈ v.divisors, if V < e then ArithmeticFunction.vonMangoldt e else 0

theorem truncatedMangoldt_nonneg (V v : ℕ) : 0 ≤ truncatedMangoldt V v := by
  apply Finset.sum_nonneg
  intro e he
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

theorem truncatedMangoldt_le_log (V v : ℕ) :
    truncatedMangoldt V v ≤ Real.log (v : ℝ) := by
  calc
    _ ≤ ∑ e ∈ v.divisors, ArithmeticFunction.vonMangoldt e := by
      apply Finset.sum_le_sum
      intro e he
      split_ifs
      · exact le_rfl
      · exact ArithmeticFunction.vonMangoldt_nonneg
    _ = _ := ArithmeticFunction.vonMangoldt_sum

@[simp] theorem truncatedMangoldt_zero (V : ℕ) : truncatedMangoldt V 0 = 0 := by
  simp [truncatedMangoldt]

@[simp] theorem truncatedMangoldt_one (V : ℕ) : truncatedMangoldt V 1 = 0 := by
  simp [truncatedMangoldt]

theorem truncatedMangoldt_div_log_nonneg (V d v : ℕ) :
    0 ≤ truncatedMangoldt V v / Real.log ((d * v : ℕ) : ℝ) :=
  div_nonneg (truncatedMangoldt_nonneg V v) (Real.log_natCast_nonneg (d * v))

theorem truncatedMangoldt_div_log_le_one (V d v : ℕ)
    (hprod : 1 < d * v) (hle : v ≤ d * v) :
    truncatedMangoldt V v / Real.log ((d * v : ℕ) : ℝ) ≤ 1 := by
  have hv : 0 < v := by
    by_contra h
    have hv0 : v = 0 := by omega
    simp [hv0] at hprod
  have hlogpos : 0 < Real.log ((d * v : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast hprod)
  have hlogle : Real.log (v : ℝ) ≤ Real.log ((d * v : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hv) (by exact_mod_cast hle)
  apply (div_le_iff₀ hlogpos).mpr
  simpa using (truncatedMangoldt_le_log V v).trans hlogle

/-- The actual arithmetic entry, before the outer `muR d` and `log p / log N`.
The reflected source is exactly the previously defined `actualSource`. -/
def rawTypeIIEntry (s : Shell) (N p V d v : ℕ) : ℝ :=
  (truncatedMangoldt V v / Real.log ((d * v : ℕ) : ℝ)) *
    actualSource s N (N - p * d * v)

theorem rawTypeIIEntry_eq_zero_of_source_eq_zero (s : Shell) (N p V d v : ℕ)
    (h : actualSource s N (N - p * d * v) = 0) :
    rawTypeIIEntry s N p V d v = 0 := by
  simp [rawTypeIIEntry, h]

theorem rawTypeIIEntry_nonzero_source (s : Shell) (N p V d v : ℕ)
    (h : rawTypeIIEntry s N p V d v ≠ 0) :
    actualSource s N (N - p * d * v) ≠ 0 := by
  intro hsource
  exact h (rawTypeIIEntry_eq_zero_of_source_eq_zero s N p V d v hsource)

theorem rawTypeIIEntry_eq_zero_of_not_shell (s : Shell) (N p V d v : ℕ)
    (h : ¬ shellMem s N (N - p * d * v)) :
    rawTypeIIEntry s N p V d v = 0 :=
  rawTypeIIEntry_eq_zero_of_source_eq_zero s N p V d v
    (actualSource_eq_zero_of_not_shell s N (N - p * d * v) h)

theorem rawTypeIIEntry_eq_zero_of_not_coprime (s : Shell) (N p V d v : ℕ)
    (h : ¬ (N - p * d * v).Coprime N) :
    rawTypeIIEntry s N p V d v = 0 :=
  rawTypeIIEntry_eq_zero_of_source_eq_zero s N p V d v
    (actualSource_eq_zero_of_not_coprime s N (N - p * d * v) h)

theorem rawTypeIIEntry_eq_zero_outside_range (s : Shell) (N p V d v : ℕ)
    (h : N - p * d * v ∉ Finset.Ico 1 N) :
    rawTypeIIEntry s N p V d v = 0 :=
  rawTypeIIEntry_eq_zero_of_source_eq_zero s N p V d v
    (actualSource_eq_zero_outside_range s N (N - p * d * v) h)

theorem rawTypeIIEntry_nonzero_support (s : Shell) (N p V d v : ℕ)
    (h : rawTypeIIEntry s N p V d v ≠ 0) :
    shellMem s N (N - p * d * v) ∧
      (N - p * d * v).Coprime N ∧ sourceRegion s N (N - p * d * v) :=
  actualSource_support s N (N - p * d * v)
    (rawTypeIIEntry_nonzero_source s N p V d v h)

theorem rawTypeIIEntry_nonzero_range (s : Shell) (N p V d v : ℕ)
    (h : rawTypeIIEntry s N p V d v ≠ 0) :
    N - p * d * v ∈ Finset.Ico 1 N := by
  by_contra hout
  exact h (rawTypeIIEntry_eq_zero_outside_range s N p V d v hout)

theorem rawTypeIIEntry_nonzero_product_lt_target (s : Shell) (N p V d v : ℕ)
    (h : rawTypeIIEntry s N p V d v ≠ 0) : p * d * v < N := by
  have hsource := rawTypeIIEntry_nonzero_source s N p V d v h
  have hpos : 0 < N - p * d * v :=
    lt_trans (by decide : 0 < 1)
      (actualSource_nonzero_gt_one s N (N - p * d * v) hsource)
  exact Nat.sub_pos_iff_lt.mp hpos

/-- The same explicit uniform height as in the existing source proof. -/
def actualSourceHeight : ℝ := (16 / 5 : ℝ) * 2 ^ 16

theorem actualSourceHeight_nonneg : 0 ≤ actualSourceHeight := by
  norm_num [actualSourceHeight]

theorem rawTypeIIEntry_abs_le_source (s : Shell) (N p V d v : ℕ)
    (hprod : 1 < d * v) (hle : v ≤ d * v) :
    |rawTypeIIEntry s N p V d v| ≤ |actualSource s N (N - p * d * v)| := by
  rw [rawTypeIIEntry, abs_mul,
    abs_of_nonneg (truncatedMangoldt_div_log_nonneg V d v)]
  calc
    _ ≤ 1 * |actualSource s N (N - p * d * v)| :=
      mul_le_mul_of_nonneg_right (truncatedMangoldt_div_log_le_one V d v hprod hle)
        (abs_nonneg _)
    _ = _ := one_mul _

theorem rawTypeIIEntry_abs_le_uniform_of_range (s : Shell) (N p V d v : ℕ)
    (hprod : 1 < d * v) (hle : v ≤ d * v)
    (hrange : N - p * d * v ∈ Finset.Ico 1 N) :
    |rawTypeIIEntry s N p V d v| ≤ Real.log (N : ℝ) * actualSourceHeight := by
  exact (rawTypeIIEntry_abs_le_source s N p V d v hprod hle).trans
    (actualSource_abs_le_uniform_log_target s N (N - p * d * v) hrange)

/-- The range premise is derived from the actual nonzero support, rather than
being assumed for a truncated natural-number subtraction. -/
theorem rawTypeIIEntry_abs_le_uniform (s : Shell) (N p V d v : ℕ)
    (hprod : 1 < d * v) (hle : v ≤ d * v) :
    |rawTypeIIEntry s N p V d v| ≤ Real.log (N : ℝ) * actualSourceHeight := by
  by_cases h : rawTypeIIEntry s N p V d v = 0
  · rw [h, abs_zero]
    exact mul_nonneg (Real.log_natCast_nonneg N) actualSourceHeight_nonneg
  · exact rawTypeIIEntry_abs_le_uniform_of_range s N p V d v hprod hle
      (rawTypeIIEntry_nonzero_range s N p V d v h)

/-- Finite boxes of integer Vaughan variables; there are no primality,
squarefreeness, or pairwise-coprimality guards here. -/
def TypeIIBox (ds vs : Finset ℕ) : Finset (ℕ × ℕ) := ds.product vs

def actualTypeIISupport (s : Shell) (N p V : ℕ) (ds vs : Finset ℕ) :
    Finset (ℕ × ℕ) :=
  (TypeIIBox ds vs).filter fun z => rawTypeIIEntry s N p V z.1 z.2 ≠ 0

theorem actualTypeIISupport_subset (s : Shell) (N p V : ℕ) (ds vs : Finset ℕ) :
    actualTypeIISupport s N p V ds vs ⊆ TypeIIBox ds vs := Finset.filter_subset _ _

theorem mem_actualTypeIISupport (s : Shell) (N p V : ℕ) (ds vs : Finset ℕ)
    (z : ℕ × ℕ) : z ∈ actualTypeIISupport s N p V ds vs ↔
      z ∈ TypeIIBox ds vs ∧ rawTypeIIEntry s N p V z.1 z.2 ≠ 0 := by
  simp [actualTypeIISupport]

theorem actualTypeIISupport_range (s : Shell) (N p V : ℕ) (ds vs : Finset ℕ)
    (z : ℕ × ℕ) (hz : z ∈ actualTypeIISupport s N p V ds vs) :
    N - p * z.1 * z.2 ∈ Finset.Ico 1 N :=
  rawTypeIIEntry_nonzero_range s N p V z.1 z.2
    ((mem_actualTypeIISupport s N p V ds vs z).mp hz).2

def rawTypeIIBoxSum (s : Shell) (N p V : ℕ) (ds vs : Finset ℕ) : ℝ :=
  ∑ z ∈ TypeIIBox ds vs, rawTypeIIEntry s N p V z.1 z.2

theorem rawTypeIIBoxSum_eq_sum_support (s : Shell) (N p V : ℕ)
    (ds vs : Finset ℕ) :
    rawTypeIIBoxSum s N p V ds vs =
      ∑ z ∈ actualTypeIISupport s N p V ds vs, rawTypeIIEntry s N p V z.1 z.2 := by
  unfold actualTypeIISupport
  rw [Finset.sum_filter]
  unfold rawTypeIIBoxSum
  apply Finset.sum_congr rfl
  intro z hz
  by_cases h : rawTypeIIEntry s N p V z.1 z.2 = 0 <;> simp [h]

/-- A finite support bound only. No asymptotic cardinality theorem is asserted. -/
theorem rawTypeIIBoxSum_abs_le_support_card (s : Shell) (N p V : ℕ)
    (ds vs : Finset ℕ)
    (hprod : ∀ z ∈ TypeIIBox ds vs, 1 < z.1 * z.2 ∧ z.2 ≤ z.1 * z.2) :
    |rawTypeIIBoxSum s N p V ds vs| ≤
      (actualTypeIISupport s N p V ds vs).card *
        (Real.log (N : ℝ) * actualSourceHeight) := by
  rw [rawTypeIIBoxSum_eq_sum_support]
  calc
    _ ≤ ∑ z ∈ actualTypeIISupport s N p V ds vs,
        |rawTypeIIEntry s N p V z.1 z.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z ∈ actualTypeIISupport s N p V ds vs,
        (Real.log (N : ℝ) * actualSourceHeight) := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨h1, h2⟩ := hprod z (actualTypeIISupport_subset s N p V ds vs hz)
      exact rawTypeIIEntry_abs_le_uniform s N p V z.1 z.2 h1 h2
    _ = _ := by simp

theorem rawTypeIIBoxSum_abs_le_of_support_card (s : Shell) (N p V : ℕ)
    (ds vs : Finset ℕ) (C : ℝ)
    (hprod : ∀ z ∈ TypeIIBox ds vs, 1 < z.1 * z.2 ∧ z.2 ≤ z.1 * z.2)
    (hcard : ((actualTypeIISupport s N p V ds vs).card : ℝ) ≤ C) :
    |rawTypeIIBoxSum s N p V ds vs| ≤ C *
      (Real.log (N : ℝ) * actualSourceHeight) := by
  exact (rawTypeIIBoxSum_abs_le_support_card s N p V ds vs hprod).trans
    (mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (Real.log_natCast_nonneg N) actualSourceHeight_nonneg))

#print axioms truncatedMangoldt_le_log
#print axioms rawTypeIIEntry_nonzero_support
#print axioms rawTypeIIEntry_abs_le_uniform
#print axioms rawTypeIIBoxSum_abs_le_of_support_card

end GoldbachChowla.TypeIIDefects
