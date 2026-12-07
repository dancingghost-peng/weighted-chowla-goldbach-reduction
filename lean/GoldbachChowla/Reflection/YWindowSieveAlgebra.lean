import GoldbachChowla.Reflection.YWindowFinite

/-! Exact algebra for the five-prime partner kernel and the exponent
conditions used by the local sieve. Distribution estimates are hypotheses
of the analytic application and are not asserted in this file. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla.YWindow

/-- A coordinate multiplied by the sum of the other partner coordinates. -/
def crossKernelTerm (x : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  x i * ((∑ j, x j) - x i) / (1 - x i)

/-- The collected kernel is a constant minus twelve nonnegative cross terms. -/
theorem kernel_eq_two_sub_cross (x : Fin 4 → ℝ)
    (hx : ∀ i, x i ≠ 1) :
    kernel x = 2 - ∑ i, crossKernelTerm x i := by
  have hterm (i : Fin 4) :
      (2 + lastCoordinate x - 2 * x i) * mark (x i) =
        3 * x i - crossKernelTerm x i := by
    have hden : 1 - x i ≠ 0 := sub_ne_zero.mpr (Ne.symm (hx i))
    unfold lastCoordinate mark crossKernelTerm
    field_simp [hden]
    ring
  unfold kernel
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold lastCoordinate
  ring

/-- The same identity with one summand for each ordered pair of distinct
partner coordinates. -/
theorem kernel_eq_two_sub_pairwise (x : Fin 4 → ℝ)
    (hx : ∀ i, x i ≠ 1) :
    kernel x = 2 - ∑ i : Fin 4, ∑ j : Fin 4,
      if i = j then 0 else x i * x j / (1 - x i) := by
  rw [kernel_eq_two_sub_cross x hx]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold crossKernelTerm
  have hsum :
      (∑ j : Fin 4, if i = j then 0 else x j) = (∑ j, x j) - x i := by
    have h := Finset.sum_erase_add (s := Finset.univ) (f := x) (by simp : i ∈ Finset.univ)
    have heq :
        (∑ j : Fin 4, if i = j then 0 else x j) =
          ∑ j ∈ Finset.univ.erase i, x j := by
      calc
        _ = ∑ j : Fin 4, if j ≠ i then x j else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hij : i = j <;> simp [hij, eq_comm]
        _ = ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), x j := by
          rw [Finset.sum_filter]
        _ = _ := by
          congr 1
          ext j
          simp [eq_comm]
    rw [heq]
    linarith
  rw [← hsum, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j <;> simp [hij]

theorem kernel_eq_two_sub_pairwise_of_mem {x : Fin 4 → ℝ} (hx : InWindow x) :
    kernel x = 2 - ∑ i : Fin 4, ∑ j : Fin 4,
      if i = j then 0 else x i * x j / (1 - x i) := by
  apply kernel_eq_two_sub_pairwise
  intro i
  have hi := (coordinate_bounds hx i).2
  linarith

theorem crossKernelTerm_nonneg {x : Fin 4 → ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i < 1) (i : Fin 4) :
    0 ≤ crossKernelTerm x i := by
  have hi : x i ≤ ∑ j, x j :=
    Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => (hx j).1)
      (Finset.mem_univ i)
  exact div_nonneg (mul_nonneg (hx i).1 (sub_nonneg.mpr hi))
    (sub_nonneg.mpr (hx i).2.le)

theorem kernel_le_two_of_mem {x : Fin 4 → ℝ} (hx : InWindow x) :
    kernel x ≤ 2 := by
  have hcoords : ∀ i, 0 ≤ x i ∧ x i < 1 := by
    intro i
    have hi := coordinate_bounds hx i
    constructor <;> linarith [hi.1, hi.2]
  rw [kernel_eq_two_sub_cross x (fun i => ne_of_lt (hcoords i).2)]
  have hsum : 0 ≤ ∑ i, crossKernelTerm x i :=
    Finset.sum_nonneg (fun i _ => crossKernelTerm_nonneg hcoords i)
  linarith

/-- The first three strict slot inequalities already bound the total
modulus exponent. No nonnegativity assumptions are needed for this algebra. -/
theorem three_slot_total_exponent_lt
    (s q1 q2 q3 theta : ℝ)
    (hfirst : q1 < s)
    (hsecond : 2*s + q2 + 2*q3 < 1)
    (hthird : theta + s + q1 + 5*q2 + 2*q3 < 2) :
    q1 + q2 + q3 < (5-theta)/8 := by
  linarith

theorem three_slot_total_exponent_lt_spectral
    (s q1 q2 q3 : ℝ)
    (hfirst : q1 < s)
    (hsecond : 2*s + q2 + 2*q3 < 1)
    (hthird : (7:ℝ)/32 + s + q1 + 5*q2 + 2*q3 < 2) :
    q1 + q2 + q3 < (153:ℝ)/256 := by
  have h := three_slot_total_exponent_lt s q1 q2 q3 ((7:ℝ)/32)
    hfirst hsecond hthird
  norm_num at h ⊢
  exact h

/-- The exact strict exponent conditions used in the local application
of the convolution distribution estimate. -/
structure SieveSlotConditions (slo shi q1 q2 q3 q2lo theta eps : ℝ) : Prop where
  first : q1 < slo - eps
  second : 2*shi + q2 + 2*q3 < 1 - 8*eps
  third : theta + shi + q1 + 5*q2 + 2*q3 < 2 - 15*eps
  fourth : 2*theta*(shi + q3 - q2lo) + shi + q1 + 5*q2 + 2*q3 < 2 - 15*eps

/-- Linear feasibility constraints after adding sieve-divisor exponents
to three fixed modulus slots. The fourth constraint is multiplied by 16
at the spectral parameter 7/32. -/
theorem split_slots_of_linear_slacks
    (slo shi q1 q2 q3 q2lo eps x y z : ℝ)
    (hfirst : x < slo - q1 - eps)
    (hsecond : y + 2*z < 1 - 8*eps - 2*shi - q2 - 2*q3)
    (hthird : x + 5*y + 2*z <
      2 - 15*eps - (7:ℝ)/32 - shi - q1 - 5*q2 - 2*q3)
    (hfourth : 16*x + 80*y + 39*z <
      16*(2 - 15*eps - shi - q1 - 5*q2 - 2*q3)
        - 7*(shi + q3 - q2lo)) :
    SieveSlotConditions slo shi (q1+x) (q2+y) (q3+z) q2lo ((7:ℝ)/32) eps := by
  constructor <;> linarith

/-- A bound on a single sieve level follows by subtracting the four true
partner-label exponents from the total modulus exponent. -/
theorem four_labels_level_lt
    (s q1 q2 q3 delta labels theta : ℝ)
    (hfirst : q1 < s)
    (hsecond : 2*s + q2 + 2*q3 < 1)
    (hthird : theta + s + q1 + 5*q2 + 2*q3 < 2)
    (hlabels : labels + delta ≤ q1 + q2 + q3) :
    delta < (5-theta)/8 - labels := by
  have h := three_slot_total_exponent_lt s q1 q2 q3 theta hfirst hsecond hthird
  linarith

theorem four_labels_level_lt_numeric
    (s q1 q2 q3 delta : ℝ)
    (hfirst : q1 < s)
    (hsecond : 2*s + q2 + 2*q3 < 1)
    (hthird : (7:ℝ)/32 + s + q1 + 5*q2 + 2*q3 < 2)
    (hlabels : (501:ℝ)/1000 + delta ≤ q1 + q2 + q3) :
    delta < (3093:ℝ)/32000 := by
  have h := four_labels_level_lt s q1 q2 q3 delta ((501:ℝ)/1000)
    ((7:ℝ)/32) hfirst hsecond hthird hlabels
  norm_num at h ⊢
  exact h

end GoldbachChowla.YWindow
