import Fractional.ActualOuterEstimate
import Fractional.CostBudgetNormalization

/-! The exact certificate plus an arbitrarily small positive tolerance.
No finite eventual bound by the certificate itself is asserted. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace GoldbachChowla.PublicSupplement.Fractional

theorem actualTripleCost_eventually_le_certificate_add (s : Shell)
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ N : ℕ in atTop, Even N →
      actualTripleCost s N ≤
        ((998957932722265 : ℝ)/10^16+eps)*(mainScale s N/Real.log N) := by
  let k : ℝ := (998957932722265 : ℝ)/10^16
  let d : ℝ := min eps 1
  let B : ℝ := k+d/2
  let D : ℝ := k+d
  let gap : ℝ := d/2
  have hd : 0 < d := lt_min heps (by norm_num)
  have hd1 : d ≤ 1 := min_le_right _ _
  have hdeps : d ≤ eps := min_le_left _ _
  have hk : 0 ≤ k := by norm_num [k]
  have hkhalf : k ≤ 1/2 := by norm_num [k]
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hB1 : B ≤ 1 := by dsimp only [B]; linarith
  have hgap : 0 < gap := half_pos hd
  obtain ⟨a,ha,haα,hprime⟩ := primeWeightedKernelSumFrom_near_alpha_eventually_le_above
    (a₀ := (3 : ℝ)/10) (by norm_num) (by norm_num) (half_pos hd)
  have houter := actualTripleCost_le_reciprocal_prime_sum_eventually s ha haα hgap
  have herror := native_sieve_error_eventually_le s (show 0 < gap/8 by positivity)
  have hnlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hprime,houter,herror,hnlog.eventually_ge_atTop 1,
    eventually_ge_atTop (2 : ℕ)] with N hprimeN houterN herrorN hL hN
  intro hEven
  have hN0 : 0 < N := by omega
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hLp : 0 < Real.log (N : ℝ) := by linarith
  have ha0 : 0 < a := lt_trans (by norm_num) ha
  rw [primeWeightedKernelSumFrom_eq_reciprocal ha0 hN1] at hprimeN
  have hK : reciprocalPrimeKernelSumFrom a N ≤ B := by
    have hI : globalHingeIntegral ≤ k := globalHingeIntegral_le_certificate
    exact hprimeN.trans (add_le_add hI le_rfl)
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
      _ = D := by dsimp only [B,D,gap]; ring
  calc
    _ ≤ (1+gap/8)*M*reciprocalPrimeKernelSumFrom a N+
        (256*(N : ℝ)/(Real.log N)^5)*reciprocalPrimeKernelSumFrom a N := houterN hEven
    _ ≤ (1+gap/8)*M*B+(256*(N : ℝ)/(Real.log N)^5)*B :=
      add_le_add (mul_le_mul_of_nonneg_left hK hlead)
        (mul_le_mul_of_nonneg_left hK hE)
    _ ≤ (1+gap/8)*M*B+(gap/8*M)*B :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right herrorN hB)
    _ = ((1+gap/8)*B+(gap/8)*B)*M := by ring
    _ ≤ D*M := mul_le_mul_of_nonneg_right hscalar hM
    _ ≤ (k+eps)*M := mul_le_mul_of_nonneg_right (add_le_add le_rfl hdeps) hM

theorem actualTripleCost_certificate_add_native_bound (s : Shell)
    {eps : ℝ} (heps : 0 < eps) :
    EventuallyEven (fun N => actualTripleCost s N ≤
      ((998957932722265 : ℝ)/10^16+eps)*(mainScale s N/Real.log N)) := by
  exact eventually_atTop.mp (actualTripleCost_eventually_le_certificate_add s heps)

theorem actualTripleCost_kappa64_native_bound (s : Shell) :
    ∀ eps : ℝ, 0 < eps → EventuallyEven (fun N => actualTripleCost s N ≤
      ((199791586544453 : ℝ)/2000000000000000+eps)*(mainScale s N/Real.log N)) := by
  intro eps heps
  convert actualTripleCost_certificate_add_native_bound s heps using 1 <;> norm_num

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.actualTripleCost_eventually_le_certificate_add
#print axioms GoldbachChowla.PublicSupplement.Fractional.actualTripleCost_kappa64_native_bound
