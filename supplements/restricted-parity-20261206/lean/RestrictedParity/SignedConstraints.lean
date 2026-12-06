import RestrictedParity.Incidence

/-! Finite dual tests for signed compensation. Detector identities and numerical
rank constraints are explicit finite premises, with quantitative error margins. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace GoldbachChowla.RestrictedParity

theorem high_detector_identity (s : Finset ℕ) (a b R : ℕ → ℝ)
    (ha : ∀ n ∈ s, a n ≠ 0 → R n = 1) :
    (∑ n ∈ s, (b n - a n) * R n) = (∑ n ∈ s, b n * R n) - mass s a := by
  simp only [sub_mul, Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  by_cases h : a n = 0
  · simp [h]
  · rw [ha n hn h, mul_one]

theorem deleted_mass_le_high_error (s : Finset ℕ) (a b R : ℕ → ℝ) (E : ℝ)
    (ha : ∀ n ∈ s, a n ≠ 0 → R n = 1)
    (herr : |∑ n ∈ s, (b n - a n) * R n| ≤ E) :
    |mass s a - ∑ n ∈ s, b n * R n| ≤ E := by
  rw [high_detector_identity s a b R ha] at herr
  simpa [abs_sub_comm] using herr

theorem frozen_high_obstruction (s : Finset ℕ) (a b R : ℕ → ℝ) (E : ℝ)
    (ha : ∀ n ∈ s, a n ≠ 0 → R n = 1)
    (hfrozen : ∀ n ∈ s, b n * R n = 0)
    (herr : |∑ n ∈ s, (b n - a n) * R n| ≤ E) : mass s a ≤ E := by
  have h := deleted_mass_le_high_error s a b R E ha herr
  rw [Finset.sum_eq_zero hfrozen, sub_zero] at h
  exact (le_abs_self _).trans h

theorem high_four_capacity (A P E : ℝ) (h : A ≤ (5 / 8 : ℝ) * P + E) :
    (8 / 5 : ℝ) * (A - E) ≤ P := by linarith

theorem high_four_zero_mass_capacity (A P T E : ℝ) (hT : T = 0)
    (h : A ≤ (5 / 8 : ℝ) * P - (9 / 16 : ℝ) * (P - T) + E) :
    16 * (A - E) ≤ P := by rw [hT] at h; linarith

theorem high_three_four_obstruction (A b3 b4 e0 e1 e3 E : ℝ)
    (h0 : b3 + b4 - A = e0) (h1 : 2*b3 + 3*b4 = e1) (h3 : b4 = e3)
    (he : |e0| + |e1| + |e3| ≤ E) : |A| ≤ E := by
  have hid : A = e1/2 - e3/2 - e0 := by linarith
  rw [hid]
  calc
    _ ≤ |e1/2 - e3/2| + |e0| := abs_sub _ _
    _ ≤ |e1|/2 + |e3|/2 + |e0| := by
      have h := abs_sub (e1/2) (e3/2)
      norm_num [abs_div] at h
      linarith
    _ ≤ E := by have := abs_nonneg e1; have := abs_nonneg e3; linarith

theorem rank_four_obstruction (A b4 e0 e2 E : ℝ)
    (h0 : b4 - A = e0) (h2 : 3*b4 = e2) (he : |e0| + |e2| ≤ E) :
    |A| ≤ E := by
  have hid : A = e2/3 - e0 := by linarith
  rw [hid]
  have h := abs_sub (e2/3) e0
  norm_num [abs_div] at h
  have := abs_nonneg e2
  linarith

theorem high_rank_exact_solution (A b5 b6 b7 J : ℝ)
    (h0 : b5+b6+b7=A) (h1 : 5*b5+6*b6+7*b7=0)
    (h2 : 10*b5-J+15*b6+21*b7=0) (h3 : J+10*b6+35*b7=0) :
    b5=(161/16:ℝ)*A ∧ b6=-(105/8:ℝ)*A ∧
    b7=(65/16:ℝ)*A ∧ J=-(175/16:ℝ)*A := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- Exact residual coefficients retain all four error terms. -/
theorem high_rank_residual_solution (A b5 b6 b7 J e0 e1 e2 e3 : ℝ)
    (h0 : b5+b6+b7-A=e0) (h1 : 5*b5+6*b6+7*b7=e1)
    (h2 : 10*b5-J+15*b6+21*b7=e2) (h3 : J+10*b6+35*b7=e3) :
    b5=(161/16:ℝ)*(A+e0)-(31/16:ℝ)*e1+(e2+e3)/16 ∧
    b6=-(105/8:ℝ)*(A+e0)+(23/8:ℝ)*e1-(e2+e3)/8 ∧
    b7=(65/16:ℝ)*(A+e0)-(15/16:ℝ)*e1+(e2+e3)/16 ∧
    J=-(175/16:ℝ)*(A+e0)+(65/16:ℝ)*e1-(15/16:ℝ)*e2+e3/16 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem rank_five_added_cost (A P T J : ℝ)
    (hm : P-T=(161/16:ℝ)*A) (hj : J=-(175/16:ℝ)*A)
    (hbound : P-4*T ≤ J) : 7*A ≤ T := by linarith

/-- Deleting prime mass must be charged to the detector error or its center. -/
theorem detector_retarget (s : Finset ℕ) (w H pi a : ℕ → ℝ) :
    (∑ n ∈ s, w n*(H n-(pi n-a n))) =
      (∑ n ∈ s, w n*(H n-pi n)) + ∑ n ∈ s, w n*a n := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  ring

end GoldbachChowla.RestrictedParity
