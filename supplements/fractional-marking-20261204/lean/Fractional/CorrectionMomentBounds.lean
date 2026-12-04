import Fractional.EulerLogMoment
import Fractional.CorrectionLogLocal
import Fractional.CorrectionUniformBounds

/-! Explicit absolute zeroth and first logarithmic moments of the literal
correction, with all dependence on N displayed by its prime factors.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.PublicSupplement.Fractional

def twoRootMassBound (N : ℕ) : ℝ :=
  Real.exp (∑' n : ℕ, twoRootAbsoluteMajorant n)*
    (∏ p∈N.primeFactors, (1+1/(p : ℝ)))^2

def twoRootLogBound (N : ℕ) : ℝ :=
  (∑' n : ℕ, twoRootLogMajorant n)+5*∑ p∈N.primeFactors, Real.log p/(p : ℝ)

theorem twoRootMassBound_nonneg (N : ℕ) : 0≤twoRootMassBound N := by
  unfold twoRootMassBound
  positivity

theorem twoRootLogBound_nonneg (N : ℕ) : 0≤twoRootLogBound N := by
  unfold twoRootLogBound
  exact add_nonneg (tsum_nonneg twoRootLogMajorant_nonneg)
    (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun p hp => by positivity)))

theorem twoRootCorrection_absolute_finiteProduct_bound (N : ℕ) (hN0 : N≠0)
    (hN : Even N) (s : Finset ℕ) (hs : ∀ p∈s, p.Prime) :
    (∏ p∈s, ∑' e : ℕ, |twoRootCorrectionAF N (p^e)|)≤twoRootMassBound N := by
  unfold twoRootMassBound
  rw [← Finset.prod_pow]
  apply prime_finite_local_product_bound hN0 twoRootAbsoluteMajorant_summable
    twoRootAbsoluteMajorant_nonneg
    (fun p hp => by
      have hh : 0≤1/(p : ℝ) := by positivity
      nlinarith)
    (fun p hp => tsum_nonneg (fun e => abs_nonneg _)) _ s hs
  intro p hp
  rw [(twoRootCorrection_absolute_local_hasSum N hp).tsum_eq]
  by_cases hd : p∣N
  · simp only [hd,ite_true]
    apply (twoRootLocalAbsoluteSum_bad hp hd).trans
    exact le_mul_of_one_le_left (sq_nonneg _)
      (by linarith [twoRootAbsoluteMajorant_nonneg p])
  · simp only [hd,ite_false,mul_one,twoRootAbsoluteMajorant_eq]
    exact twoRootLocalAbsoluteSum_good hN hp hd

theorem twoRootCorrection_log_finiteSum_bound (N : ℕ) (hN0 : N≠0)
    (hN : Even N) (s : Finset ℕ) (hs : ∀ p∈s, p.Prime) :
    (∑ p∈s, ∑' e : ℕ,
      |twoRootCorrectionAF N (p^e)| * Real.log ((p^e : ℕ) : ℝ))≤twoRootLogBound N := by
  have hb (p : ℕ) (hp : p.Prime) : twoRootLocalLogSum N p≤
      twoRootLogMajorant p+(if p∣N then 5*(Real.log p/(p : ℝ)) else 0) := by
    by_cases hd : p∣N
    · simpa only [hd,ite_true] using
        (twoRootLocalLogSum_bad hp hd).trans
          (le_add_of_nonneg_left (twoRootLogMajorant_nonneg p))
    · simpa only [hd,ite_false,add_zero,twoRootLogMajorant] using
        twoRootLocalLogSum_good hN hp hd
  have hsub : s.filter (fun p => p∣N)⊆N.primeFactors := by
    intro p hp
    obtain ⟨hps,hpd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hs p hps,hpd,hN0⟩
  have hbad : (∑ p∈s, if p∣N then 5*(Real.log p/(p : ℝ)) else 0)≤
      5*∑ p∈N.primeFactors, Real.log p/(p : ℝ) := by
    rw [← Finset.sum_filter,← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp hn => by positivity)
  calc
    _ =∑ p∈s, twoRootLocalLogSum N p := by
      apply Finset.sum_congr rfl
      intro p hp
      exact (twoRootCorrection_log_local_hasSum N (hs p hp)).tsum_eq
    _ ≤∑ p∈s, (twoRootLogMajorant p+
        (if p∣N then 5*(Real.log p/(p : ℝ)) else 0)) :=
      Finset.sum_le_sum (fun p hp => hb p (hs p hp))
    _ =(∑ p∈s, twoRootLogMajorant p)+
        ∑ p∈s, (if p∣N then 5*(Real.log p/(p : ℝ)) else 0) :=
      Finset.sum_add_distrib
    _ ≤twoRootLogBound N := add_le_add
      (Summable.sum_le_tsum s (fun p hp => twoRootLogMajorant_nonneg p)
        twoRootLogMajorant_summable) hbad

theorem twoRootCorrection_log_summable_bound (N : ℕ) (hN0 : N≠0) (hN : Even N) :
    Summable (fun n : ℕ => |twoRootCorrectionAF N n| * Real.log n) ∧
      (∑' n : ℕ, |twoRootCorrectionAF N n| * Real.log n)≤
        twoRootMassBound N*twoRootLogBound N := by
  apply multiplicative_log_summable_of_local_bounds
    (by simp) (by simp)
    (fun hmn => by rw [(twoRootCorrectionAF_isMultiplicative N).map_mul_of_coprime hmn,
      abs_mul])
    (fun n => abs_nonneg _)
    (fun hp => (twoRootCorrection_absolute_local_hasSum N hp).summable)
    (fun hp => (twoRootCorrection_log_local_hasSum N hp).summable)
    (twoRootMassBound_nonneg N) (twoRootLogBound_nonneg N)
    (fun M => twoRootCorrection_absolute_finiteProduct_bound N hN0 hN M.primesBelow
      (fun p hp => Nat.prime_of_mem_primesBelow hp))
    (fun M => twoRootCorrection_log_finiteSum_bound N hN0 hN M.primesBelow
      (fun p hp => Nat.prime_of_mem_primesBelow hp))

theorem twoRootCorrection_absolute_mass_bound (N : ℕ) (hN0 : N≠0) (hN : Even N) :
    (∑' n : ℕ, |twoRootCorrectionAF N n|)≤twoRootMassBound N := by
  have habs := (twoRootCorrection_absolute_summable N hN0 hN).2
  apply habs.trans
  unfold twoRootMassBound
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [← Finset.prod_pow]
  exact Finset.prod_le_prod₀
    (fun p hp => (zero_le_one.trans (one_le_twoRootLocalAbsoluteSum N p)))
    (fun p hp => twoRootLocalAbsoluteSum_bad (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp))

theorem twoRootCorrection_uniform_moments :
    ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, N≠0 → Even N → 2≤Real.log N →
      1≤Real.log (Real.log N) →
      (∑' n : ℕ, |twoRootCorrectionAF N n|)≤C*(Real.log (Real.log N))^2 ∧
      (∑' n : ℕ, |twoRootCorrectionAF N n| * Real.log n)≤
        C*(Real.log (Real.log N))^3 := by
  obtain ⟨c,hc,hbounds⟩ := primeFactors_uniform_loglog_bounds
  let E := Real.exp (∑' n : ℕ, twoRootAbsoluteMajorant n)
  let D := ∑' n : ℕ, twoRootLogMajorant n
  let A := E*c^2
  let B := D+5+5*c
  have hE : 0<E := Real.exp_pos _
  have hD : 0≤D := tsum_nonneg twoRootLogMajorant_nonneg
  have hA : 0<A := mul_pos hE (sq_pos_of_pos hc)
  have hB : 0<B := by dsimp [B]; linarith
  refine ⟨A*(B+1)+1,by positivity, ?_⟩
  intro N hN0 hN hlog hll
  obtain ⟨hprod,hsum⟩ := hbounds N hN0 hlog
  let L := Real.log (Real.log N)
  have hL : 1≤L := hll
  have hM : twoRootMassBound N≤A*L^2 := by
    have hprod0 : 0≤∏ p∈N.primeFactors, (1+1/(p : ℝ)) := by positivity
    have hh := pow_le_pow_left₀ hprod0 hprod 2
    unfold twoRootMassBound
    calc
      _ ≤E*(c*L)^2 := mul_le_mul_of_nonneg_left hh hE.le
      _ =A*L^2 := by dsimp [A]; ring
  have hQ : twoRootLogBound N≤B*L := by
    unfold twoRootLogBound
    change D+5*(∑ p∈N.primeFactors, Real.log p/(p : ℝ))≤B*L
    dsimp [B]
    have hdl := mul_le_mul_of_nonneg_left hL hD
    have hcl := mul_le_mul_of_nonneg_left hL hc.le
    change (∑ p∈N.primeFactors, Real.log p/(p : ℝ))≤L+c at hsum
    nlinarith
  constructor
  · apply (twoRootCorrection_absolute_mass_bound N hN0 hN).trans
    apply hM.trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg L)
    nlinarith
  · apply (twoRootCorrection_log_summable_bound N hN0 hN).2.trans
    have hh := mul_le_mul hM hQ (twoRootLogBound_nonneg N)
      (mul_nonneg hA.le (sq_nonneg L))
    calc
      _ ≤(A*L^2)*(B*L) := hh
      _ =(A*B)*L^3 := by ring
      _ ≤(A*(B+1)+1)*L^3 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

end GoldbachChowla.PublicSupplement.Fractional
