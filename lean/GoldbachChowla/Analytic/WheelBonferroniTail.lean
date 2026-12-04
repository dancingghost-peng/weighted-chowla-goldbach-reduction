import GoldbachChowla.Analytic.WheelBonferroniDensity
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Positivity

/-! A factorial and an exponential bound for the finite weighted Bonferroni
remainder. The proof uses polynomial induction and positive exponential terms,
without Stirling's formula or Mertens' theorem. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

theorem pow_add_ge_first_two (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    x^(n+1) + (n+1 : ℝ)*y*x^n ≤ (x+y)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have he : 0 ≤ (n+1 : ℝ)*y^2*x^n := by positivity
    calc
      x^(n+1+1) + (n+1+1 : ℝ)*y*x^(n+1)
          ≤ x^(n+1+1) + (n+1+1 : ℝ)*y*x^(n+1) + (n+1 : ℝ)*y^2*x^n :=
        le_add_of_nonneg_right he
      _ = (x^(n+1) + (n+1 : ℝ)*y*x^n)*(x+y) := by
        simp only [pow_succ]
        ring
      _ ≤ (x+y)^(n+1)*(x+y) := mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
      _ = (x+y)^(n+1+1) := (pow_succ _ _).symm

theorem factorial_mul_weightedElementary_le_pow {α : Type*}
    (s : Finset α) (u : α → ℝ) (r : ℕ) (hu : ∀ p ∈ s, 0 ≤ u p) :
    (r.factorial : ℝ)*weightedElementary s u r ≤ (∑ p ∈ s, u p)^r := by
  classical
  revert r hu
  induction s using Finset.induction_on with
  | empty =>
    intro r _
    cases r <;> simp [weightedElementary_empty]
  | @insert a s ha ih =>
    intro r hu
    have hua := hu a (Finset.mem_insert_self a s)
    have hus : ∀ p ∈ s, 0 ≤ u p := fun p hp => hu p (Finset.mem_insert_of_mem hp)
    have hsum : 0 ≤ ∑ p ∈ s, u p := Finset.sum_nonneg hus
    cases r with
    | zero => simp [weightedElementary_zero]
    | succ r =>
      calc
        ((r+1).factorial : ℝ)*weightedElementary (insert a s) u (r+1) =
            ((r+1).factorial : ℝ)*weightedElementary s u (r+1) +
              (r+1 : ℝ)*u a*((r.factorial : ℝ)*weightedElementary s u r) := by
          rw [weightedElementary_insert s u a ha r, Nat.factorial_succ]
          push_cast
          ring
        _ ≤ (∑ p ∈ s, u p)^(r+1) + (r+1 : ℝ)*u a*(∑ p ∈ s, u p)^r := by
          exact add_le_add (ih (r+1) hus)
            (mul_le_mul_of_nonneg_left (ih r hus) (by positivity))
        _ ≤ ((∑ p ∈ s, u p)+u a)^(r+1) := pow_add_ge_first_two _ _ hsum hua r
        _ = (∑ p ∈ insert a s, u p)^(r+1) := by rw [Finset.sum_insert ha, add_comm]

theorem weightedElementary_le_pow_div_factorial {α : Type*}
    (s : Finset α) (u : α → ℝ) (r : ℕ) (hu : ∀ p ∈ s, 0 ≤ u p) :
    weightedElementary s u r ≤ (∑ p ∈ s, u p)^r / (r.factorial : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos r)).mpr
  simpa only [mul_comm] using factorial_mul_weightedElementary_le_pow s u r hu

theorem weightedBonferroni_error_le_factorial {α : Type*}
    (s : Finset α) (u : α → ℝ) (r : ℕ)
    (hu : ∀ p ∈ s, 0 ≤ u p ∧ u p ≤ 1) :
    |weightedBonferroni s u r - (∏ p ∈ s, (1-u p))| ≤
      (∑ p ∈ s, u p)^(r+1) / ((r+1).factorial : ℝ) :=
  (weightedBonferroni_error_le_elementary s u r hu).trans
    (weightedElementary_le_pow_div_factorial s u (r+1) (fun p hp => (hu p hp).1))

theorem pow_div_factorial_le_exp_twice_div_two_pow (s : ℝ) (hs : 0 ≤ s) (r : ℕ) :
    s^r / (r.factorial : ℝ) ≤ Real.exp (2*s) / (2 : ℝ)^r := by
  apply (le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) r)).mpr
  calc
    (s^r / (r.factorial : ℝ)) * 2^r = (2*s)^r / (r.factorial : ℝ) := by
      rw [mul_pow]
      ring
    _ ≤ _ := Real.pow_div_factorial_le_exp (2*s) (by linarith) r

theorem weightedBonferroni_error_le_exponential {α : Type*}
    (s : Finset α) (u : α → ℝ) (r : ℕ)
    (hu : ∀ p ∈ s, 0 ≤ u p ∧ u p ≤ 1) :
    |weightedBonferroni s u r - (∏ p ∈ s, (1-u p))| ≤
      Real.exp (2*∑ p ∈ s, u p) / (2 : ℝ)^(r+1) :=
  (weightedBonferroni_error_le_factorial s u r hu).trans
    (pow_div_factorial_le_exp_twice_div_two_pow _
      (Finset.sum_nonneg (fun p hp => (hu p hp).1)) (r+1))

end GoldbachChowla
