import Fractional.PrimeEndpoint

/-! Exact cancellation of logarithmic-prime masses against the ab kernel.
This is algebra on the actual finite sums, without a sieve-counting estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open MeasureTheory Filter
open scoped Interval BigOperators Topology Classical

namespace GoldbachChowla.PublicSupplement.Fractional

theorem actualTightKernel_logWeight_cancel {x y P Q : ℝ}
    (hx : x≠0) (hy : y≠0) (hP : P≠0) (hQ : Q≠0) :
    actualTightKernel (x,y)*(x/P*(y/Q)) =
      16*hingeWeight tightLamR x*hingeWeight tightLamR y/(P*Q*(1-x-y)^2) := by
  by_cases hs : 1-x-y=0
  · simp [actualTightKernel,kernel,hs]
  · unfold actualTightKernel kernel
    field_simp
    <;> ring

def reciprocalPrimeKernelSumFrom (a : ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ GoldbachChowla.PrimeHarmonic.primeHarmonicBox N
      (fun _ : Fin 2 => a) (fun _ => tightLamR),
    16*hingeWeight tightLamR (primeLogPoint N p).1*
      hingeWeight tightLamR (primeLogPoint N p).2 /
      ((p 0 : ℝ)*(p 1 : ℝ)*(1-(primeLogPoint N p).1-(primeLogPoint N p).2)^2)

theorem primeWeightedKernelSumFrom_eq_reciprocal {a : ℝ} (ha : 0<a)
    {N : ℕ} (hN : (1 : ℝ)<N) :
    primeWeightedKernelSumFrom a N=reciprocalPrimeKernelSumFrom a N := by
  unfold primeWeightedKernelSumFrom continuousPrimeLogSum reciprocalPrimeKernelSumFrom
  apply Finset.sum_congr rfl
  intro p hp
  have h := (GoldbachChowla.PrimeHarmonic.mem_primeHarmonicBox_iff hN).1 hp
  have hx0 : 0<(primeLogPoint N p).1 := ha.trans (h 0).2.1
  have hy0 : 0<(primeLogPoint N p).2 := ha.trans (h 1).2.1
  have hp0 : (p 0 : ℝ)≠0 := by exact_mod_cast (h 0).1.ne_zero
  have hp1 : (p 1 : ℝ)≠0 := by exact_mod_cast (h 1).1.ne_zero
  rw [Fin.prod_univ_two]
  have hw0 : (Real.log (p 0)/(p 0 : ℝ))/Real.log N=
      (primeLogPoint N p).1/(p 0 : ℝ) := by
    dsimp [primeLogPoint]
    ring
  have hw1 : (Real.log (p 1)/(p 1 : ℝ))/Real.log N=
      (primeLogPoint N p).2/(p 1 : ℝ) := by
    dsimp [primeLogPoint]
    ring
  rw [hw0,hw1]
  exact actualTightKernel_logWeight_cancel hx0.ne' hy0.ne' hp0 hp1

theorem reciprocalPrimeKernelSumFrom_eventually_le {a ε : ℝ}
    (ha : 0<a) (hab : a<tightLamR) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, reciprocalPrimeKernelSumFrom a N≤hingeKernelSquareIntegral a+ε := by
  filter_upwards [primeWeightedKernelSumFrom_eventually_le ha hab hε,
    eventually_ge_atTop (2 : ℕ)] with N hN hN2
  have hN1 : (1 : ℝ)<N := by exact_mod_cast hN2
  rwa [primeWeightedKernelSumFrom_eq_reciprocal ha hN1] at hN

theorem exists_lower_endpoint_reciprocalSum_lt_displayed :
    ∃ a : ℝ, 0<a ∧ a<(8 : ℝ)/25 ∧
      ∀ᶠ N : ℕ in atTop, reciprocalPrimeKernelSumFrom a N<(998957933 : ℝ)/10^10 := by
  obtain ⟨a,ha,haα,h⟩ := exists_lower_endpoint_primeSum_lt_displayed
  refine ⟨a,ha,haα,?_⟩
  filter_upwards [h,eventually_ge_atTop (2 : ℕ)] with N hN hN2
  have hN1 : (1 : ℝ)<N := by exact_mod_cast hN2
  rwa [primeWeightedKernelSumFrom_eq_reciprocal ha hN1] at hN

theorem exists_lower_endpoint_reciprocalSum_lt_displayed_above :
    ∃ a : ℝ, (3 : ℝ)/10<a ∧ a<(8 : ℝ)/25 ∧
      ∀ᶠ N : ℕ in atTop, reciprocalPrimeKernelSumFrom a N<(998957933 : ℝ)/10^10 := by
  obtain ⟨a,ha,haα,h⟩ := exists_lower_endpoint_primeSum_lt_displayed_above
  refine ⟨a,ha,haα,?_⟩
  filter_upwards [h,eventually_ge_atTop (2 : ℕ)] with N hN hN2
  have hN1 : (1 : ℝ)<N := by exact_mod_cast hN2
  have ha0 : 0<a := lt_trans (by norm_num) ha
  rwa [primeWeightedKernelSumFrom_eq_reciprocal ha0 hN1] at hN

theorem exists_lower_endpoint_reciprocalSum_le_budget :
    ∃ a : ℝ, (3 : ℝ)/10<a ∧ a<(8 : ℝ)/25 ∧
      ∀ᶠ N : ℕ in atTop, reciprocalPrimeKernelSumFrom a N≤certifiedPrimeBudget := by
  obtain ⟨a,ha,haα,h⟩ := exists_lower_endpoint_primeSum_le_budget
  refine ⟨a,ha,haα,?_⟩
  filter_upwards [h,eventually_ge_atTop (2 : ℕ)] with N hN hN2
  have hN1 : (1 : ℝ)<N := by exact_mod_cast hN2
  have ha0 : 0<a := lt_trans (by norm_num) ha
  rwa [primeWeightedKernelSumFrom_eq_reciprocal ha0 hN1] at hN

#print axioms actualTightKernel_logWeight_cancel
#print axioms primeWeightedKernelSumFrom_eq_reciprocal
#print axioms reciprocalPrimeKernelSumFrom_eventually_le
#print axioms exists_lower_endpoint_reciprocalSum_lt_displayed
#print axioms exists_lower_endpoint_reciprocalSum_lt_displayed_above
#print axioms exists_lower_endpoint_reciprocalSum_le_budget

end GoldbachChowla.PublicSupplement.Fractional
