import Fractional.ActualPrimeBox
import Fractional.ActualFiberAnalytic
import Fractional.PrimeOuterRemainder

/-! Summation of the proved physical per-fiber estimates over the exact
actual marked fibers. The final theorem has no per-fiber estimate premise. -/
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open MeasureTheory Filter
open scoped Interval BigOperators Topology Classical

namespace GoldbachChowla.PublicSupplement.Fractional

theorem weightedFiber_main_error_algebra {L P Q x y : ℝ}
    (hL : L≠0) (hP : P≠0) (hQ : Q≠0) (hs : 1-x-y≠0)
    (W M V eps : ℝ) :
    2*L*(W*((8+eps)*M/(P*Q*(L*(1-x-y))^2)+2048*(V/(P*Q))/L^6)) =
      (1+eps/8)*(M/L)*(16*W/(P*Q*(1-x-y)^2))+
      (4096*V/L^5)*(W/(P*Q)) := by
  field_simp
  <;> ring

theorem actualTripleCost_le_reciprocal_prime_sum_eventually (s : Shell) {a eps : ℝ}
    (ha : (3 : ℝ)/10<a) (haα : a<(8 : ℝ)/25) (heps : 0<eps) :
    ∀ᶠ N : ℕ in atTop, Even N →
      actualTripleCost s N≤
        (1+eps/8)*(mainScale s N/Real.log N)*reciprocalPrimeKernelSumFrom a N+
        (256*(N : ℝ)/(Real.log N)^5)*reciprocalPrimeKernelSumFrom a N := by
  have hlam : (1 : ℝ)/3<tightLamR := by norm_num [tightLamR,tightCutoffQ]
  have hlam1 : tightLamR≤1 := by norm_num [tightLamR,tightCutoffQ]
  have hlamHalf : tightLamR<(1 : ℝ)/2 := by norm_num [tightLamR,tightCutoffQ]
  have ha0 : 0<a := lt_trans (by norm_num) ha
  have hactual := actualWeightedFibers_eq_primeBox_eventually s haα hlam hlam1
  have hcount := actualFiberCount_uniform_primeBox s ha haα hlamHalf heps
  filter_upwards [hactual,hcount,eventually_ge_atTop (2 : ℕ)] with N hactualN hcountN hN2
  intro heven
  have hN : 1<N := by omega
  have hN1 : (1 : ℝ)<N := by exact_mod_cast hN
  have hL : 0<Real.log N := Real.log_pos hN1
  let B := GoldbachChowla.PrimeHarmonic.primeHarmonicBox N
    (fun _ : Fin 2 => a) (fun _ => tightLamR)
  have hpoint (p : Fin 2→ℕ) (hp : p∈B) :
      2*Real.log N*(hingeWeight tightLamR (primeLogPoint N p).1*
        hingeWeight tightLamR (primeLogPoint N p).2*actualFiberCount s N (p 0) (p 1)) ≤
      (1+eps/8)*(mainScale s N/Real.log N)*
        (16*hingeWeight tightLamR (primeLogPoint N p).1*
          hingeWeight tightLamR (primeLogPoint N p).2 /
          ((p 0 : ℝ)*(p 1 : ℝ)*(1-(primeLogPoint N p).1-(primeLogPoint N p).2)^2))+
      (4096*(N : ℝ)/(Real.log N)^5)*
        (hingeWeight tightLamR (primeLogPoint N p).1*
          hingeWeight tightLamR (primeLogPoint N p).2/((p 0 : ℝ)*(p 1 : ℝ))) := by
    have hp' := (GoldbachChowla.PrimeHarmonic.mem_primeHarmonicBox_iff hN1).1 hp
    have hc := hcountN heven (p 0) (p 1) (hp' 0).1 (hp' 1).1
      (hp' 0).2.1 (hp' 0).2.2 (hp' 1).2.1 (hp' 1).2.2
    have hW : 0≤hingeWeight tightLamR (primeLogPoint N p).1*
        hingeWeight tightLamR (primeLogPoint N p).2 :=
      mul_nonneg (hingeWeight_nonneg hlam) (hingeWeight_nonneg hlam)
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hW)
      (mul_nonneg (by norm_num : (0 : ℝ)≤2) hL.le)
    rw [actualFiberH_log_eq hN (hp' 0).1.pos (hp' 1).1.pos] at hh
    have hp0 : (p 0 : ℝ)≠0 := by exact_mod_cast (hp' 0).1.ne_zero
    have hp1 : (p 1 : ℝ)≠0 := by exact_mod_cast (hp' 1).1.ne_zero
    have hs : 0<1-(primeLogPoint N p).1-(primeLogPoint N p).2 := by
      have h0 := (hp' 0).2.2
      have h1 := (hp' 1).2.2
      have hcut : 2*tightLamR<1 := by norm_num [tightLamR,tightCutoffQ]
      change Real.log (p 0)/Real.log N≤tightLamR at h0
      change Real.log (p 1)/Real.log N≤tightLamR at h1
      dsimp only [primeLogPoint]
      linarith
    calc
      _ ≤ 2*Real.log N*(
          (hingeWeight tightLamR (primeLogPoint N p).1*
            hingeWeight tightLamR (primeLogPoint N p).2)*
          ((8+eps)*mainScale s N/
            ((p 0 : ℝ)*(p 1 : ℝ)*(Real.log N*
              (1-(primeLogPoint N p).1-(primeLogPoint N p).2))^2)+
            2048*((N : ℝ)/((p 0 : ℝ)*(p 1 : ℝ)))/(Real.log N)^6)) := by
        simpa only [mainScale,actualFiberH,primeLogPoint,mul_assoc] using hh
      _ = _ := by
        have heq := weightedFiber_main_error_algebra hL.ne' hp0 hp1 hs.ne'
          (hingeWeight tightLamR (primeLogPoint N p).1*
            hingeWeight tightLamR (primeLogPoint N p).2)
          (mainScale s N) (N : ℝ) eps
        convert heq using 1 <;> ring
  have hsum := Finset.sum_le_sum (s := B) hpoint
  have hcost := actualTripleCost_le_weighted_fibers s hN hlam
  rw [hactualN,Finset.mul_sum] at hcost
  have hcost' := hcost.trans hsum
  have heq :
      (∑ p∈B,
        ((1+eps/8)*(mainScale s N/Real.log N)*
          (16*hingeWeight tightLamR (primeLogPoint N p).1*
            hingeWeight tightLamR (primeLogPoint N p).2 /
            ((p 0 : ℝ)*(p 1 : ℝ)*(1-(primeLogPoint N p).1-(primeLogPoint N p).2)^2))+
        (4096*(N : ℝ)/(Real.log N)^5)*
          (hingeWeight tightLamR (primeLogPoint N p).1*
            hingeWeight tightLamR (primeLogPoint N p).2/((p 0 : ℝ)*(p 1 : ℝ))))) =
      (1+eps/8)*(mainScale s N/Real.log N)*reciprocalPrimeKernelSumFrom a N+
        (4096*(N : ℝ)/(Real.log N)^5)*reciprocalMarkMassFrom a N := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    rfl
  rw [heq] at hcost'
  have hmass := reciprocalMarkMassFrom_le_kernel ha0 hN1
  have hscale : 0≤256*(N : ℝ)/(Real.log N)^5 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hmass hscale
  have herr : (4096*(N : ℝ)/(Real.log N)^5)*reciprocalMarkMassFrom a N≤
      (256*(N : ℝ)/(Real.log N)^5)*reciprocalPrimeKernelSumFrom a N := by
    convert hmul using 1 <;> ring
  linarith only [hcost',herr]

#print axioms actualTripleCost_le_reciprocal_prime_sum_eventually

end GoldbachChowla.PublicSupplement.Fractional
