import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw

/-!
# Exact finite defects for the Type II supplement

All results in this file are finite real algebra.  They do not assume or assert
an analytic estimate for the actual source, a sieve remainder, or a Type II sum.
-/

namespace GoldbachChowla.TypeIIDefects

open scoped BigOperators

variable {ι : Type*}

/-- The ordered double-sum version of Lagrange's identity. -/
theorem ordered_lagrange_identity (s : Finset ι) (x a : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, (x i * a j - x j * a i) ^ 2) =
      2 * ((∑ i ∈ s, (x i) ^ 2) * (∑ i ∈ s, (a i) ^ 2) -
        (∑ i ∈ s, x i * a i) ^ 2) := by
  have hterm : ∀ i j, (x i * a j - x j * a i) ^ 2 =
      (x i) ^ 2 * (a j) ^ 2 + (a i) ^ 2 * (x j) ^ 2 -
        2 * (x i * a i) * (x j * a j) := by
    intro i j
    ring
  have hcross : (∑ i ∈ s, ∑ j ∈ s, 2 * (x i * a i) * (x j * a j)) =
      2 * (∑ i ∈ s, x i * a i) ^ 2 := by
    calc
      _ = 2 * (∑ i ∈ s, ∑ j ∈ s, (x i * a i) * (x j * a j)) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = 2 * ((∑ i ∈ s, x i * a i) * (∑ j ∈ s, x j * a j)) := by
        rw [Finset.sum_mul_sum]
      _ = _ := by ring
  calc
    _ = (∑ i ∈ s, ∑ j ∈ s, (x i) ^ 2 * (a j) ^ 2) +
        (∑ i ∈ s, ∑ j ∈ s, (a i) ^ 2 * (x j) ^ 2) -
        (∑ i ∈ s, ∑ j ∈ s, 2 * (x i * a i) * (x j * a j)) := by
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = _ := by
      rw [hcross, ← Finset.sum_mul_sum, ← Finset.sum_mul_sum]
      ring

/-- A variance defect, retaining every ordered pair rather than discarding it. -/
theorem ordered_variance_identity (s : Finset ι) (x : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, (x i - x j) ^ 2) =
      2 * ((s.card : ℝ) * (∑ i ∈ s, (x i) ^ 2) -
        (∑ i ∈ s, x i) ^ 2) := by
  simpa [mul_comm] using ordered_lagrange_identity s x (fun _ => 1)

/-- The Cauchy defect is nonnegative, with a proof through its exact square sum. -/
theorem cauchy_defect_nonneg (s : Finset ι) (x a : ι → ℝ) :
    0 ≤ (∑ i ∈ s, (x i) ^ 2) * (∑ i ∈ s, (a i) ^ 2) -
      (∑ i ∈ s, x i * a i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (x i * a j - x j * a i) ^ 2 :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => sq_nonneg _
  rw [ordered_lagrange_identity] at hnonneg
  linarith

theorem variance_defect_nonneg (s : Finset ι) (x : ι → ℝ) :
    0 ≤ (s.card : ℝ) * (∑ i ∈ s, (x i) ^ 2) -
      (∑ i ∈ s, x i) ^ 2 := by
  simpa [mul_comm] using cauchy_defect_nonneg s x (fun _ => 1)

/-- Restrict a finite sum to a genuine containing support. -/
theorem sum_eq_sum_support (s t : Finset ι) (x : ι → ℝ)
    (hst : s ⊆ t) (hzero : ∀ i ∈ t, i ∉ s → x i = 0) :
    (∑ i ∈ t, x i) = ∑ i ∈ s, x i := by
  symm
  exact Finset.sum_subset hst fun i hit his => hzero i hit his

/-- Lagrange's exact identity on the genuine support of the second factor.
The first factor is unrestricted outside that support. -/
theorem support_lagrange_identity (s t : Finset ι) (x a : ι → ℝ)
    (hst : s ⊆ t) (hzero : ∀ i ∈ t, i ∉ s → a i = 0) :
    (∑ i ∈ t, x i * a i) ^ 2 =
      (∑ i ∈ s, (x i) ^ 2) * (∑ i ∈ s, (a i) ^ 2) -
        (1 / 2 : ℝ) *
          (∑ i ∈ s, ∑ j ∈ s, (x i * a j - x j * a i) ^ 2) := by
  have hsum := sum_eq_sum_support s t (fun i => x i * a i) hst (by
    intro i hit his
    simp [hzero i hit his])
  rw [hsum]
  have h := ordered_lagrange_identity s x a
  linarith

theorem support_cauchy_bound (s t : Finset ι) (x a : ι → ℝ)
    (hst : s ⊆ t) (hzero : ∀ i ∈ t, i ∉ s → a i = 0) :
    (∑ i ∈ t, x i * a i) ^ 2 ≤
      (∑ i ∈ s, (x i) ^ 2) * (∑ i ∈ s, (a i) ^ 2) := by
  rw [support_lagrange_identity s t x a hst hzero]
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (x i * a j - x j * a i) ^ 2 :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => sq_nonneg _
  nlinarith

/-- The support deficit and the variation inside the support are both retained. -/
theorem support_defect_identity (s t : Finset ι) (x : ι → ℝ)
    (hst : s ⊆ t) (hzero : ∀ i ∈ t, i ∉ s → x i = 0) :
    (t.card : ℝ) * (∑ i ∈ t, (x i) ^ 2) - (∑ i ∈ t, x i) ^ 2 =
      ((t.card : ℝ) - (s.card : ℝ)) * (∑ i ∈ s, (x i) ^ 2) +
        (1 / 2 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, (x i - x j) ^ 2) := by
  have hsum := sum_eq_sum_support s t x hst hzero
  have hsq := sum_eq_sum_support s t (fun i => (x i) ^ 2) hst (by
    intro i hit his
    simp [hzero i hit his])
  rw [hsum, hsq, ordered_variance_identity]
  ring

/-- The known zero entries already supply a lower bound for the full defect. -/
theorem support_defect_lower_bound (s t : Finset ι) (x : ι → ℝ)
    (hst : s ⊆ t) (hzero : ∀ i ∈ t, i ∉ s → x i = 0) :
    ((t.card : ℝ) - (s.card : ℝ)) * (∑ i ∈ s, (x i) ^ 2) ≤
      (t.card : ℝ) * (∑ i ∈ t, (x i) ^ 2) - (∑ i ∈ t, x i) ^ 2 := by
  rw [support_defect_identity s t x hst hzero]
  have hsquares : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => sq_nonneg _
  nlinarith

/-- An unsquared identity retaining the sign of the original linear form. -/
theorem one_sided_square_identity (s : Finset ι) (x a : ι → ℝ) (t : ℝ) :
    2 * t * (∑ i ∈ s, x i * a i) =
      (∑ i ∈ s, (x i) ^ 2) + t ^ 2 * (∑ i ∈ s, (a i) ^ 2) -
        ∑ i ∈ s, (x i - t * a i) ^ 2 := by
  have hterm : ∀ i, (x i - t * a i) ^ 2 =
      (x i) ^ 2 + t ^ 2 * (a i) ^ 2 - 2 * t * (x i * a i) := by
    intro i
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

/-- Young's inequality with its exact nonnegative square defect. -/
theorem young_square_identity (t x y : ℝ) (ht : t ≠ 0) :
    t * x ^ 2 + y ^ 2 / t - 2 * x * y = (t * x - y) ^ 2 / t := by
  field_simp
  ring

theorem young_one_sided (t x y : ℝ) (ht : 0 < t) :
    2 * x * y ≤ t * x ^ 2 + y ^ 2 / t := by
  have h := div_nonneg (sq_nonneg (t * x - y)) ht.le
  rw [← young_square_identity t x y (ne_of_gt ht)] at h
  linarith

/-- A support-sensitive absolute-value bound: zeros outside `s` are retained. -/
theorem abs_sum_le_card_mul_of_support (s t : Finset ι) (x : ι → ℝ) (B : ℝ)
    (hst : s ⊆ t) (hzero : ∀ i ∈ t, i ∉ s → x i = 0)
    (hbound : ∀ i ∈ s, |x i| ≤ B) :
    |∑ i ∈ t, x i| ≤ (s.card : ℝ) * B := by
  rw [sum_eq_sum_support s t x hst hzero]
  calc
    |∑ i ∈ s, x i| ≤ ∑ i ∈ s, |x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, B := Finset.sum_le_sum hbound
    _ = (s.card : ℝ) * B := by simp

/-- The generic weighted finite-support bound used before any analytic input. -/
theorem abs_sum_mul_le_card_mul_of_support (s t : Finset ι)
    (a f : ι → ℝ) (A B : ℝ) (hst : s ⊆ t)
    (hzero : ∀ i ∈ t, i ∉ s → f i = 0)
    (ha : ∀ i ∈ s, |a i| ≤ A) (hf : ∀ i ∈ s, |f i| ≤ B) :
    |∑ i ∈ t, a i * f i| ≤ (s.card : ℝ) * (A * B) := by
  apply abs_sum_le_card_mul_of_support s t (fun i => a i * f i) (A * B) hst
  · intro i hit his
    simp [hzero i hit his]
  · intro i his
    rw [abs_mul]
    exact mul_le_mul (ha i his) (hf i his) (abs_nonneg _)
      (le_trans (abs_nonneg _) (ha i his))

end GoldbachChowla.TypeIIDefects
