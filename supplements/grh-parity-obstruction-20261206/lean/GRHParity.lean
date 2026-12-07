import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Reflected sign discrepancy

A finite exponential-potential argument chooses signs simultaneously for a family of
linear observations. Reflection turns those signs into orientations of the pairs
whose sum is the prescribed even target.
-/

open scoped BigOperators
open Finset

namespace GoldbachGRHParity

noncomputable section

def sign (b : Bool) : ℝ := if b then 1 else -1

private theorem exp_pair_le (x a : ℝ) :
    Real.exp (x + a) + Real.exp (x - a) ≤ 2 * Real.exp (x + a ^ 2 / 2) := by
  calc
    Real.exp (x + a) + Real.exp (x - a) =
        Real.exp x * (2 * Real.cosh a) := by
      rw [Real.exp_add, sub_eq_add_neg, Real.exp_add, Real.cosh_eq]
      ring
    _ ≤ Real.exp x * (2 * Real.exp (a ^ 2 / 2)) := by
      gcongr
      exact Real.cosh_le_exp_half_sq a
    _ = 2 * Real.exp (x + a ^ 2 / 2) := by rw [Real.exp_add]; ring

/-- The conditional exponential potential does not increase when assigning a sign. -/
theorem exists_signs_exp_potential {ι J : Type*} [DecidableEq ι] [Fintype J]
    (s : Finset ι) (a : J → ι → ℝ) (x : J → ℝ) :
    ∃ ε : ι → Bool,
      ∑ j, Real.exp (x j + ∑ i ∈ s, sign (ε i) * a j i) ≤
        ∑ j, Real.exp (x j + ∑ i ∈ s, (a j i) ^ 2 / 2) := by
  induction s using Finset.induction_on generalizing x with
  | empty => exact ⟨fun _ => true, by simp⟩
  | @insert p s hp ih =>
    let energy (j : J) := ∑ i ∈ s, (a j i) ^ 2 / 2
    let next (b : Bool) (j : J) := x j + sign b * a j p
    let bound := ∑ j, Real.exp (x j + ∑ i ∈ insert p s, (a j i) ^ 2 / 2)
    have pairBound :
        (∑ j, Real.exp (next true j + energy j)) +
          (∑ j, Real.exp (next false j + energy j)) ≤ 2 * bound := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have h := exp_pair_le (x j + energy j) (a j p)
      simpa [next, energy, bound, sign, Finset.sum_insert hp, sub_eq_add_neg, add_assoc,
        add_left_comm, add_comm] using h
    obtain ⟨b, hb⟩ : ∃ b : Bool, (∑ j, Real.exp (next b j + energy j)) ≤ bound := by
      by_cases h : (∑ j, Real.exp (next true j + energy j)) ≤ bound
      · exact ⟨true, h⟩
      · exact ⟨false, by linarith⟩
    obtain ⟨ε, hε⟩ := ih (next b)
    refine ⟨Function.update ε p b, ?_⟩
    have hsum (j : J) :
        (∑ i ∈ s, sign (Function.update ε p b i) * a j i) =
          ∑ i ∈ s, sign (ε i) * a j i := by
      apply Finset.sum_congr rfl
      intro i hi
      have ine : i ≠ p := by
        intro e
        exact hp (e ▸ hi)
      simp [Function.update_of_ne ine]
    calc
      (∑ j, Real.exp (x j + ∑ i ∈ insert p s, sign (Function.update ε p b i) * a j i)) =
          ∑ j, Real.exp (next b j + ∑ i ∈ s, sign (ε i) * a j i) := by
        simp [Finset.sum_insert hp, hsum, next, add_assoc]
      _ ≤ ∑ j, Real.exp (next b j + energy j) := hε
      _ ≤ bound := hb

/-- A one-sided discrepancy bound with exact, row-dependent energies. -/
theorem exists_signs_one_sided {ι J : Type*} [DecidableEq ι] [Fintype ι] [Fintype J]
    (a : J → ι → ℝ) (threshold : J → ℝ)
    (budget : (∑ j, Real.exp (-threshold j + (∑ i, (a j i) ^ 2) / 2)) < 1) :
    ∃ ε : ι → Bool, ∀ j, (∑ i, sign (ε i) * a j i) < threshold j := by
  obtain ⟨ε, hε⟩ := exists_signs_exp_potential univ a (fun j => -threshold j)
  simp_rw [← Finset.sum_div] at hε
  refine ⟨ε, fun j => ?_⟩
  have hj : Real.exp (-threshold j + ∑ i, sign (ε i) * a j i) < 1 :=
    lt_of_le_of_lt
      (Finset.single_le_sum
        (f := fun k : J => Real.exp (-threshold k + ∑ i, sign (ε i) * a k i))
        (fun _ _ => (Real.exp_pos _).le) (mem_univ j))
      (lt_of_le_of_lt hε budget)
  have hz := (Real.exp_lt_exp).mp (by simpa only [Real.exp_zero] using hj :
      Real.exp (-threshold j + ∑ i, sign (ε i) * a j i) < Real.exp 0)
  linarith

def signedRows {ι J : Type*} (a : J → ι → ℝ) (k : J × Bool) (i : ι) : ℝ :=
  sign k.2 * a k.1 i

/-- An exponential budget for simultaneous two-sided discrepancy, of an
arbitrary finite real observation family. -/
theorem exists_signs_two_sided {ι J : Type*} [DecidableEq ι] [Fintype ι] [Fintype J]
    (a : J → ι → ℝ) (threshold : J → ℝ)
    (budget : 2 * (∑ j, Real.exp (-threshold j + (∑ i, (a j i) ^ 2) / 2)) < 1) :
    ∃ ε : ι → Bool, ∀ j, |∑ i, sign (ε i) * a j i| < threshold j := by
  have hbudget : (∑ k : J × Bool,
      Real.exp (-threshold k.1 + (∑ i, (signedRows a k i) ^ 2) / 2)) < 1 := by
    have hsq (k : J × Bool) (i : ι) : (signedRows a k i) ^ 2 = (a k.1 i) ^ 2 := by
      cases k.2 <;> simp [signedRows, sign]
    simp_rw [hsq]
    simpa [Fintype.sum_prod_type, Finset.mul_sum, Fintype.sum_bool, two_mul] using budget
  obtain ⟨ε, hε⟩ := exists_signs_one_sided (signedRows a) (fun k => threshold k.1) hbudget
  refine ⟨ε, fun j => abs_lt.mpr ⟨?_, ?_⟩⟩
  · have hn := hε (j, false)
    have pull : (∑ i, sign (ε i) * signedRows a (j, false) i) =
        -(∑ i, sign (ε i) * a j i) := by
      simp [signedRows, sign, Finset.sum_neg_distrib, mul_neg]
    rw [pull] at hn
    linarith
  · simpa [signedRows, sign] using hε (j, true)

/-- The usual optimized exponential bound for a uniform variance cap. -/
theorem exists_signs_with_variance {ι J : Type*} [DecidableEq ι] [Fintype ι] [Fintype J]
    (a : J → ι → ℝ) {variance tolerance : ℝ}
    (hvariance : 0 < variance) (htolerance : 0 < tolerance)
    (energy : ∀ j, (∑ i, (a j i) ^ 2) ≤ variance)
    (budget : 2 * (Fintype.card J : ℝ) *
        Real.exp (-(tolerance ^ 2) / (2 * variance)) < 1) :
    ∃ ε : ι → Bool, ∀ j, |∑ i, sign (ε i) * a j i| < tolerance := by
  let t := tolerance / variance
  have ht : 0 < t := div_pos htolerance hvariance
  let scaled (j : J) (i : ι) := t * a j i
  have exponential (j : J) :
      Real.exp (-(t * tolerance) + (∑ i, (scaled j i) ^ 2) / 2) ≤
        Real.exp (-(tolerance ^ 2) / (2 * variance)) := by
    apply Real.exp_le_exp.mpr
    have squares : (∑ i, (scaled j i) ^ 2) = t ^ 2 * ∑ i, (a j i) ^ 2 := by
      simp [scaled, mul_pow, Finset.mul_sum]
    rw [squares]
    have main : -(t * tolerance) + t ^ 2 * variance / 2 =
        -(tolerance ^ 2) / (2 * variance) := by
      dsimp [t]
      field_simp
      ring
    rw [← main]
    gcongr
    exact energy j
  have hbudget : 2 * (∑ j, Real.exp (-(t * tolerance) +
      (∑ i, (scaled j i) ^ 2) / 2)) < 1 := by
    apply lt_of_le_of_lt _ budget
    have h := Finset.sum_le_sum (fun j (_ : j ∈ (univ : Finset J)) => exponential j)
    simp only [sum_const, card_univ, nsmul_eq_mul] at h
    linarith
  obtain ⟨ε, hε⟩ := exists_signs_two_sided scaled (fun _ => t * tolerance) hbudget
  refine ⟨ε, fun j => ?_⟩
  have hs := hε j
  have hscale : (∑ i, sign (ε i) * scaled j i) = t * ∑ i, sign (ε i) * a j i := by
    simp [scaled, Finset.mul_sum, mul_left_comm]
  rw [hscale, abs_mul, abs_of_pos ht] at hs
  exact (mul_lt_mul_iff_of_pos_left ht).mp hs

def reflectedWeight (m : ℕ) (mass : ℕ → ℝ) (ε : Fin m → Bool) (n : ℕ) : ℝ :=
  if hn : n < m then
    if ε ⟨n, hn⟩ then 2 * mass n else 0
  else if hn : m < n ∧ n ≤ 2 * m then
    if ε ⟨2 * m - n, by omega⟩ then 0 else 2 * mass n
  else 0

theorem reflectedWeight_left (m : ℕ) (mass : ℕ → ℝ) (ε : Fin m → Bool) (i : Fin m) :
    reflectedWeight m mass ε i = (1 + sign (ε i)) * mass i := by
  rw [reflectedWeight, dite_eq_left i.isLt]
  cases ε i <;> norm_num [sign]

theorem reflectedWeight_right (m : ℕ) (mass : ℕ → ℝ) (ε : Fin m → Bool) (i : Fin m) :
    reflectedWeight m mass ε (2 * m - i) = (1 - sign (ε i)) * mass (2 * m - i) := by
  have hi := i.isLt
  have hn : ¬ 2 * m - (i : ℕ) < m := by omega
  have hr : m < 2 * m - (i : ℕ) ∧ 2 * m - (i : ℕ) ≤ 2 * m := by omega
  rw [reflectedWeight, dite_eq_right hn, dite_eq_left hr]
  have he : (⟨2 * m - (2 * m - (i : ℕ)), by omega⟩ : Fin m) = i := by
    apply Fin.ext
    simp
    omega
  rw [he]
  cases ε i <;> norm_num [sign]

@[simp] theorem reflectedWeight_middle (m : ℕ) (mass : ℕ → ℝ) (ε : Fin m → Bool) :
    reflectedWeight m mass ε m = 0 := by simp [reflectedWeight]

@[simp] theorem reflectedWeight_outside (m : ℕ) (mass : ℕ → ℝ) (ε : Fin m → Bool)
    {n : ℕ} (hn : 2 * m < n) : reflectedWeight m mass ε n = 0 := by
  have h₁ : ¬ n < m := by omega
  have h₂ : ¬ (m < n ∧ n ≤ 2 * m) := by omega
  simp [reflectedWeight, h₁, h₂]

theorem reflectedWeight_values (m : ℕ) (mass : ℕ → ℝ) (ε : Fin m → Bool) (n : ℕ) :
    reflectedWeight m mass ε n = 0 ∨ reflectedWeight m mass ε n = 2 * mass n := by
  unfold reflectedWeight
  split
  · split <;> simp
  · split
    · split <;> simp
    · exact Or.inl rfl

theorem reflectedWeight_zero_product (m : ℕ) (mass : ℕ → ℝ) (ε : Fin m → Bool)
    (n : ℕ) : reflectedWeight m mass ε n * reflectedWeight m mass ε (2 * m - n) = 0 := by
  by_cases hout : 2 * m < n
  · rw [reflectedWeight_outside m mass ε hout, zero_mul]
  by_cases hl : n < m
  · let i : Fin m := ⟨n, hl⟩
    change reflectedWeight m mass ε i * reflectedWeight m mass ε (2 * m - i) = 0
    rw [reflectedWeight_left, reflectedWeight_right]
    cases ε i <;> simp [sign]
  by_cases hm : n = m
  · simp [hm]
  · let i : Fin m := ⟨2 * m - n, by omega⟩
    have hi : 2 * m - (i : ℕ) = n := by dsimp [i]; omega
    change reflectedWeight m mass ε n * reflectedWeight m mass ε i = 0
    conv_lhs => arg 1; rw [← hi, reflectedWeight_right]
    rw [reflectedWeight_left]
    cases ε i <;> simp [sign]

theorem sum_range_reflection (m : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ range (2 * m + 1), f n =
      (∑ i : Fin m, (f i + f (2 * m - i))) + f m := by
  rw [show 2 * m + 1 = (m + 1) + m by omega, Finset.sum_range_add,
    Finset.sum_range_succ, Fin.sum_univ_eq_sum_range (fun n => f n + f (2 * m - n)),
    Finset.sum_add_distrib]
  rw [← Finset.sum_range_reflect (fun i => f (m + 1 + i)) m]
  have eqHigh :
      (∑ i ∈ range m, f (m + 1 + (m - 1 - i))) = ∑ i ∈ range m, f (2 * m - i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have bound := Finset.mem_range.mp hi
    congr 1
    omega
  rw [eqHigh]
  ring

def pairRead (m : ℕ) (mass f : ℕ → ℝ) (i : Fin m) : ℝ :=
  mass i * f i - mass (2 * m - i) * f (2 * m - i)

theorem reflected_read_error (m : ℕ) (mass f : ℕ → ℝ) (ε : Fin m → Bool) :
    (∑ n ∈ range (2 * m + 1), (reflectedWeight m mass ε n - mass n) * f n) =
      (∑ i : Fin m, sign (ε i) * pairRead m mass f i) - mass m * f m := by
  rw [sum_range_reflection (f := fun n => (reflectedWeight m mass ε n - mass n) * f n),
    reflectedWeight_middle]
  have terms :
      (∑ i : Fin m, ((reflectedWeight m mass ε i - mass i) * f i +
        (reflectedWeight m mass ε (2 * m - i) - mass (2 * m - i)) * f (2 * m - i))) =
      ∑ i : Fin m, sign (ε i) * pairRead m mass f i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [reflectedWeight_left, reflectedWeight_right, pairRead]
    ring
  rw [terms]
  ring

theorem sum_pairRead_sq_le (m : ℕ) (mass f : ℕ → ℝ)
    (bounded : ∀ n ≤ 2 * m, |f n| ≤ 1) :
    (∑ i : Fin m, (pairRead m mass f i) ^ 2) ≤
      2 * ∑ n ∈ range (2 * m + 1), (mass n) ^ 2 := by
  have sq (n : ℕ) (hn : n ≤ 2 * m) : (mass n * f n) ^ 2 ≤ (mass n) ^ 2 := by
    have h : (f n) ^ 2 ≤ 1 := by
      have h₁ := abs_nonneg (f n)
      have h₂ := bounded n hn
      rw [← sq_abs]
      nlinarith
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (mass n))]
  calc
    (∑ i : Fin m, (pairRead m mass f i) ^ 2) ≤
        ∑ i : Fin m, 2 * ((mass i) ^ 2 + (mass (2 * m - i)) ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      have bound := i.isLt
      have hl := sq i (by omega)
      have hr := sq (2 * m - i) (by omega)
      unfold pairRead
      nlinarith [sq_nonneg (mass i * f i + mass (2 * m - i) * f (2 * m - i))]
    _ ≤ 2 * ∑ n ∈ range (2 * m + 1), (mass n) ^ 2 := by
      rw [← Finset.mul_sum, sum_range_reflection]
      linarith [sq_nonneg (mass m)]

/-- Orient all pairs using a cap on their actual row energies. The only
unpaired observation term is the reading of the midpoint. -/
theorem exists_reflected_model_of_pair_energy {J : Type*} [Fintype J]
    (m : ℕ) (mass : ℕ → ℝ)
    (observations : J → ℕ → ℝ) (hnonneg : ∀ n, 0 ≤ mass n)
    {variance tolerance : ℝ} (hvariance : 0 < variance) (htolerance : 0 < tolerance)
    (energy : ∀ j, (∑ i : Fin m, (pairRead m mass (observations j) i) ^ 2) ≤ variance)
    (budget : 2 * (Fintype.card J : ℝ) *
      Real.exp (-(tolerance ^ 2) / (2 * variance)) < 1) :
    ∃ w : ℕ → ℝ, (∀ n, w n = 0 ∨ w n = 2 * mass n) ∧
      (∀ n, 0 ≤ w n ∧ w n ≤ 2 * mass n) ∧
      (∀ n, w n * w (2 * m - n) = 0) ∧
      (∀ j, |∑ n ∈ range (2 * m + 1), (w n - mass n) * observations j n| <
        tolerance + |mass m * observations j m|) := by
  obtain ⟨ε, hε⟩ := exists_signs_with_variance
    (fun j => pairRead m mass (observations j)) hvariance htolerance energy budget
  refine ⟨reflectedWeight m mass ε, reflectedWeight_values m mass ε, ?_,
    reflectedWeight_zero_product m mass ε, ?_⟩
  · intro n
    rcases reflectedWeight_values m mass ε n with h | h <;> rw [h] <;> constructor <;>
      linarith [hnonneg n]
  · intro j
    rw [reflected_read_error]
    exact (abs_sub _ _).trans_lt (add_lt_add_of_lt_of_le (hε j) le_rfl)

/-- Uniform bound for bounded observations in terms of the base weight. -/
theorem exists_reflected_model {J : Type*} [Fintype J] (m : ℕ) (mass : ℕ → ℝ)
    (observations : J → ℕ → ℝ) (hnonneg : ∀ n, 0 ≤ mass n)
    (bounded : ∀ j n, n ≤ 2 * m → |observations j n| ≤ 1)
    {variance tolerance : ℝ} (hvariance : 0 < variance) (htolerance : 0 < tolerance)
    (energy : 2 * (∑ n ∈ range (2 * m + 1), (mass n) ^ 2) ≤ variance)
    (budget : 2 * (Fintype.card J : ℝ) *
      Real.exp (-(tolerance ^ 2) / (2 * variance)) < 1) :
    ∃ w : ℕ → ℝ, (∀ n, w n = 0 ∨ w n = 2 * mass n) ∧
      (∀ n, 0 ≤ w n ∧ w n ≤ 2 * mass n) ∧
      (∀ n, w n * w (2 * m - n) = 0) ∧
      (∀ j, |∑ n ∈ range (2 * m + 1), (w n - mass n) * observations j n| <
        tolerance + mass m) := by
  have rows (j : J) : (∑ i : Fin m, (pairRead m mass (observations j) i) ^ 2) ≤
      variance := (sum_pairRead_sq_le m mass (observations j) (bounded j)).trans energy
  obtain ⟨w, hvalues, henvelope, hzero, hread⟩ :=
    exists_reflected_model_of_pair_energy m mass observations hnonneg
      hvariance htolerance rows budget
  refine ⟨w, hvalues, henvelope, hzero, fun j => (hread j).trans_le ?_⟩
  have hmid : |mass m * observations j m| ≤ mass m := by
    rw [abs_mul, abs_of_nonneg (hnonneg m)]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (bounded j m (by omega)) (hnonneg m)
  exact add_le_add le_rfl hmid

/-- The exact logarithmic threshold works whenever the observation family
is nonempty and the variance cap is positive. -/
theorem logarithmic_budget {observations : ℕ} {variance : ℝ}
    (hobservations : 0 < observations) (hvariance : 0 < variance) :
    let tolerance := Real.sqrt (2 * variance * Real.log (4 * (observations : ℝ)))
    0 < tolerance ∧
      2 * (observations : ℝ) * Real.exp (-(tolerance ^ 2) / (2 * variance)) < 1 := by
  dsimp
  have hn : (1 : ℝ) ≤ observations := by exact_mod_cast hobservations
  have harg : (1 : ℝ) < 4 * observations := by linarith
  have hlog := Real.log_pos harg
  have hrad : 0 < 2 * variance * Real.log (4 * (observations : ℝ)) := by positivity
  refine ⟨Real.sqrt_pos.2 hrad, ?_⟩
  rw [Real.sq_sqrt hrad.le]
  have e : -(2 * variance * Real.log (4 * (observations : ℝ))) / (2 * variance) =
      -Real.log (4 * (observations : ℝ)) := by
    field_simp
  rw [e, Real.exp_neg, Real.exp_log (by positivity)]
  have result : 2 * (observations : ℝ) * (4 * (observations : ℝ))⁻¹ = 1 / 2 := by
    field_simp
    norm_num
  rw [result]
  norm_num

/-- Logarithmic discrepancy with the variance computed from the paired
differences and a separate midpoint contribution for each observation. -/
theorem exists_reflected_model_pair_energy_logarithmic
    {J : Type*} [Fintype J] [Nonempty J] (m : ℕ) (mass : ℕ → ℝ)
    (observations : J → ℕ → ℝ) (hnonneg : ∀ n, 0 ≤ mass n)
    {variance : ℝ} (hvariance : 0 < variance)
    (energy : ∀ j, (∑ i : Fin m, (pairRead m mass (observations j) i) ^ 2) ≤ variance) :
    ∃ w : ℕ → ℝ, (∀ n, w n = 0 ∨ w n = 2 * mass n) ∧
      (∀ n, 0 ≤ w n ∧ w n ≤ 2 * mass n) ∧
      (∀ n, w n * w (2 * m - n) = 0) ∧
      (∀ j, |∑ n ∈ range (2 * m + 1), (w n - mass n) * observations j n| <
        Real.sqrt (2 * variance * Real.log (4 * (Fintype.card J : ℝ))) +
          |mass m * observations j m|) := by
  obtain ⟨positive, budget⟩ := logarithmic_budget (Fintype.card_pos (α := J)) hvariance
  exact exists_reflected_model_of_pair_energy m mass observations hnonneg
    hvariance positive energy budget

/-- The single-target theorem at its logarithmic observation-count bound. -/
theorem exists_reflected_model_logarithmic {J : Type*} [Fintype J] [Nonempty J]
    (m : ℕ) (mass : ℕ → ℝ) (observations : J → ℕ → ℝ)
    (hnonneg : ∀ n, 0 ≤ mass n) (bounded : ∀ j n, n ≤ 2 * m → |observations j n| ≤ 1)
    {variance : ℝ} (hvariance : 0 < variance)
    (energy : 2 * (∑ n ∈ range (2 * m + 1), (mass n) ^ 2) ≤ variance) :
    ∃ w : ℕ → ℝ, (∀ n, w n = 0 ∨ w n = 2 * mass n) ∧
      (∀ n, 0 ≤ w n ∧ w n ≤ 2 * mass n) ∧
      (∀ n, w n * w (2 * m - n) = 0) ∧
      (∀ j, |∑ n ∈ range (2 * m + 1), (w n - mass n) * observations j n| <
        Real.sqrt (2 * variance * Real.log (4 * (Fintype.card J : ℝ))) + mass m) := by
  obtain ⟨positive, budget⟩ := logarithmic_budget (Fintype.card_pos (α := J)) hvariance
  exact exists_reflected_model m mass observations hnonneg bounded
    hvariance positive energy budget

/-- A block system with an unbounded sequence of even targets separated far
enough that two points from earlier blocks cannot sum to the next target. -/
structure SeparatedTargets where
  half : ℕ → ℕ
  separated : ∀ j, 2 * (2 * half j) < 2 * half (j + 1)
  unbounded : ∀ n, ∃ j, n ≤ 2 * half j

namespace SeparatedTargets

def target (blocks : SeparatedTargets) (j : ℕ) : ℕ := 2 * blocks.half j

theorem target_strict (blocks : SeparatedTargets) : StrictMono blocks.target := by
  apply strictMono_nat_of_lt_succ
  intro j
  have h := blocks.separated j
  dsimp [target]
  omega

def blockIndex (blocks : SeparatedTargets) (n : ℕ) : ℕ :=
  Nat.find (blocks.unbounded n)

theorem le_target_index (blocks : SeparatedTargets) (n : ℕ) :
    n ≤ blocks.target (blocks.blockIndex n) := Nat.find_spec (blocks.unbounded n)

theorem blockIndex_le (blocks : SeparatedTargets) {n j : ℕ}
    (hn : n ≤ blocks.target j) : blocks.blockIndex n ≤ j :=
  Nat.find_min' (blocks.unbounded n) hn

def blockWeight (blocks : SeparatedTargets) (mass : ℕ → ℝ)
    (orientations : (j : ℕ) → Fin (blocks.half j) → Bool) (n : ℕ) : ℝ :=
  let j := blocks.blockIndex n
  if j = 0 ∨ blocks.target (j - 1) < blocks.target j - n then
    reflectedWeight (blocks.half j) mass (orientations j) n
  else 0

theorem blockWeight_values (blocks : SeparatedTargets) (mass : ℕ → ℝ)
    (orientations : (j : ℕ) → Fin (blocks.half j) → Bool) (n : ℕ) :
    blocks.blockWeight mass orientations n = 0 ∨
      blocks.blockWeight mass orientations n = 2 * mass n := by
  by_cases h : blocks.blockIndex n = 0 ∨
      blocks.target (blocks.blockIndex n - 1) < blocks.target (blocks.blockIndex n) - n
  · simpa [blockWeight, h] using reflectedWeight_values (blocks.half (blocks.blockIndex n))
      mass (orientations (blocks.blockIndex n)) n
  · simp [blockWeight, h]

private theorem blockWeight_zero_of_earlier_partner (blocks : SeparatedTargets)
    (mass : ℕ → ℝ) (orientations : (j : ℕ) → Fin (blocks.half j) → Bool)
    {n j : ℕ} (hj : blocks.blockIndex n = j) (hjpos : 0 < j)
    (partner : blocks.target j - n ≤ blocks.target (j - 1)) :
    blocks.blockWeight mass orientations n = 0 := by
  simp [blockWeight, hj, Nat.ne_of_gt hjpos, not_lt.mpr partner]

/-- All prescribed targets vanish for the very same block weight.
This holds for arbitrary orientations, including those selected for one-variable tests. -/
theorem blockWeight_zero_product (blocks : SeparatedTargets) (mass : ℕ → ℝ)
    (orientations : (j : ℕ) → Fin (blocks.half j) → Bool) (j n : ℕ)
    (hn : n ≤ blocks.target j) :
    blocks.blockWeight mass orientations n *
      blocks.blockWeight mass orientations (blocks.target j - n) = 0 := by
  let p := blocks.target j - n
  have hp : p ≤ blocks.target j := Nat.sub_le _ _
  have kn := blocks.blockIndex_le hn
  have kp := blocks.blockIndex_le hp
  have flip : blocks.target j - p = n := by dsimp [p]; omega
  change blocks.blockWeight mass orientations n * blocks.blockWeight mass orientations p = 0
  by_cases hnj : blocks.blockIndex n = j
  · by_cases hpj : blocks.blockIndex p = j
    · have wn : blocks.blockWeight mass orientations n =
          if j = 0 ∨ blocks.target (j - 1) < blocks.target j - n then
            reflectedWeight (blocks.half j) mass (orientations j) n else 0 := by
        exact congrArg (fun k => if k = 0 ∨ blocks.target (k - 1) < blocks.target k - n then
          reflectedWeight (blocks.half k) mass (orientations k) n else 0) hnj
      have wp : blocks.blockWeight mass orientations p =
          if j = 0 ∨ blocks.target (j - 1) < blocks.target j - p then
            reflectedWeight (blocks.half j) mass (orientations j) p else 0 := by
        exact congrArg (fun k => if k = 0 ∨ blocks.target (k - 1) < blocks.target k - p then
          reflectedWeight (blocks.half k) mass (orientations k) p else 0) hpj
      rw [wn, wp]
      split
      · split
        · exact reflectedWeight_zero_product (blocks.half j) mass (orientations j) n
        · exact mul_zero _
      · exact zero_mul _
    · have earlier : p ≤ blocks.target (j - 1) :=
        (blocks.le_target_index p).trans (blocks.target_strict.monotone (by omega))
      rw [blocks.blockWeight_zero_of_earlier_partner mass orientations hnj (by omega) earlier,
        zero_mul]
  · have earlier : n ≤ blocks.target (j - 1) :=
      (blocks.le_target_index n).trans (blocks.target_strict.monotone (by omega))
    by_cases hpj : blocks.blockIndex p = j
    · have cross : blocks.target j - p ≤ blocks.target (j - 1) := by simpa [flip] using earlier
      rw [blocks.blockWeight_zero_of_earlier_partner mass orientations hpj (by omega) cross,
        mul_zero]
    · have earlierP : p ≤ blocks.target (j - 1) :=
        (blocks.le_target_index p).trans (blocks.target_strict.monotone (by omega))
      have separated := blocks.separated (j - 1)
      have step : j - 1 + 1 = j := by omega
      rw [step] at separated
      change 2 * blocks.target (j - 1) < blocks.target j at separated
      dsimp [p] at earlierP
      omega

/-- The target's entire weighted additive convolution vanishes. -/
theorem blockWeight_zero_convolution (blocks : SeparatedTargets) (mass : ℕ → ℝ)
    (orientations : (j : ℕ) → Fin (blocks.half j) → Bool) (j : ℕ) :
    ∑ n ∈ range (blocks.target j + 1),
      blocks.blockWeight mass orientations n *
        blocks.blockWeight mass orientations (blocks.target j - n) = 0 := by
  apply Finset.sum_eq_zero
  intro n hn
  exact blocks.blockWeight_zero_product mass orientations j n (by simpa using hn)

end SeparatedTargets

/-! Exact algebraic screening rules. The public note states the corresponding
admissibility conditions on any arithmetic model. -/

theorem candidate14_exact {mass rough liouville three margin : ℝ}
    (split : mass = (rough - liouville) / 2 - three) :
    liouville ≤ rough - 2 * three - margin ↔ margin / 2 ≤ mass := by
  constructor <;> intro h <;> linarith

theorem rejects_below_double {ref value cap : ℝ}
    (model : value = 2 * ref) (strictCap : cap < 2 * ref) : ¬ value ≤ cap := by
  linarith

/-- If a fixed partner mandates zeros on a set of points and the modified source
never increases, the removed mass on those points is charged to total loss. -/
theorem fixed_partner_capacity {ι : Type*} (s : Finset ι) (hits : ι → Prop)
    [DecidablePred hits] (mass w : ι → ℝ) (cap : ∀ i ∈ s, w i ≤ mass i)
    (cleared : ∀ i ∈ s, hits i → w i = 0) :
    (∑ i ∈ s.filter hits, mass i) ≤ ∑ i ∈ s, (mass i - w i) := by
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i hi
  by_cases h : hits i
  · simp [h, cleared i hi h]
  · simpa [h] using sub_nonneg.mpr (cap i hi)

#print axioms exists_reflected_model_pair_energy_logarithmic
#print axioms exists_reflected_model_logarithmic
#print axioms SeparatedTargets.blockWeight_zero_convolution
#print axioms candidate14_exact
#print axioms rejects_below_double
#print axioms fixed_partner_capacity

end

end GoldbachGRHParity
