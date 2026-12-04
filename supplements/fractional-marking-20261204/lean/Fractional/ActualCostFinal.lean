import Fractional.ActualOuterEstimate
import Fractional.CostBudgetNormalization

/-! The final budget closure for the original actualTripleCost. The outer
prime estimate and the strict integral budget are both proved imports. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace GoldbachChowla.PublicSupplement.Fractional

theorem actualTripleCost_eventually_le_displayed (s : Shell) :
    ∀ᶠ N : ℕ in atTop, Even N →
      actualTripleCost s N ≤ (998957933 : ℝ)/10^10*(mainScale s N/Real.log N) := by
  obtain ⟨a,ha,haα,hK⟩ := exists_lower_endpoint_reciprocalSum_le_budget
  let D : ℝ := (998957933 : ℝ)/10^10
  let B : ℝ := certifiedPrimeBudget
  let gap : ℝ := D-B
  have hB : 0 ≤ B := certifiedPrimeBudget_nonneg
  have hB1 : B ≤ 1 := by norm_num [B,certifiedPrimeBudget]
  have hgap : 0 < gap := sub_pos.mpr certifiedPrimeBudget_lt_displayed
  have houter := actualTripleCost_le_reciprocal_prime_sum_eventually s ha haα hgap
  have herror := native_sieve_error_eventually_le s (show 0 < gap/8 by positivity)
  have hnlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hK,houter,herror,hnlog.eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℕ)] with N hKN houterN herrorN hL hN
  intro hEven
  have hN0 : 0 < N := by omega
  have hLp : 0 < Real.log (N : ℝ) := by linarith
  let M : ℝ := mainScale s N/Real.log N
  have hM : 0 ≤ M := div_nonneg (mainScale_pos s hN0).le hLp.le
  have hlead : 0 ≤ (1+gap/8)*M := mul_nonneg (by positivity) hM
  have hE : 0 ≤ 256*(N : ℝ)/(Real.log N)^5 := by positivity
  have hscalar : (1+gap/8)*B+(gap/8)*B ≤ D := by
    have hh := mul_le_mul_of_nonneg_left hB1 (show 0 ≤ gap/4 by positivity)
    calc
      _ = B+(gap/4)*B := by ring
      _ ≤ B+gap/4 := by simpa only [mul_one] using add_le_add (le_refl B) hh
      _ ≤ B+gap := add_le_add le_rfl (by linarith only [hgap])
      _ = D := by dsimp only [gap]; ring
  calc
    _ ≤ (1+gap/8)*M*reciprocalPrimeKernelSumFrom a N+
        (256*(N : ℝ)/(Real.log N)^5)*reciprocalPrimeKernelSumFrom a N := houterN hEven
    _ ≤ (1+gap/8)*M*B+(256*(N : ℝ)/(Real.log N)^5)*B :=
      add_le_add (mul_le_mul_of_nonneg_left hKN hlead)
        (mul_le_mul_of_nonneg_left hKN hE)
    _ ≤ (1+gap/8)*M*B+(gap/8*M)*B :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right herrorN hB)
    _ = ((1+gap/8)*B+(gap/8)*B)*M := by ring
    _ ≤ D*M := mul_le_mul_of_nonneg_right hscalar hM

theorem actualTripleCost_eventually_le_one_tenth (s : Shell) :
    ∀ᶠ N : ℕ in atTop, Even N →
      actualTripleCost s N ≤ (1 : ℝ)/10*(mainScale s N/Real.log N) := by
  filter_upwards [actualTripleCost_eventually_le_displayed s,
    eventually_ge_atTop (2 : ℕ)] with N hN hN2
  intro hEven
  have hM : 0 ≤ mainScale s N/Real.log N :=
    div_nonneg (mainScale_pos s (by omega)).le (Real.log_natCast_nonneg N)
  exact (hN hEven).trans (mul_le_mul_of_nonneg_right (by norm_num) hM)

theorem actualTripleCost_displayed_native_bound (s : Shell) :
    EventuallyEven (fun N => actualTripleCost s N ≤
      (998957933 : ℝ)/10^10*(mainScale s N/Real.log N)) := by
  exact eventually_atTop.mp (actualTripleCost_eventually_le_displayed s)

theorem actualTripleCost_one_tenth_native_bound (s : Shell) :
    EventuallyEven (fun N => actualTripleCost s N ≤
      (1 : ℝ)/10*(mainScale s N/Real.log N)) := by
  exact eventually_atTop.mp (actualTripleCost_eventually_le_one_tenth s)

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.actualTripleCost_eventually_le_displayed
#print axioms GoldbachChowla.PublicSupplement.Fractional.actualTripleCost_eventually_le_one_tenth
#print axioms GoldbachChowla.PublicSupplement.Fractional.actualTripleCost_displayed_native_bound
