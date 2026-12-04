import Fractional.ActualCost
import Mathlib.Data.Nat.PrimeFin

/-! A faithful finite marking majorant for the actual arithmetic local cost.
This file does not assume or prove an asymptotic sieve bound. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla.PublicSupplement.Fractional

def primeMarkSum (lam : ℝ) (N n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, hingeWeight lam (Real.log p/Real.log N)

theorem primeMarkSum_nonneg {lam : ℝ} (hlam : (1 : ℝ)/3<lam) (N n : ℕ) :
    0≤primeMarkSum lam N n := by
  unfold primeMarkSum
  exact Finset.sum_nonneg fun p hp => hingeWeight_nonneg hlam

theorem primeFactors_three {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    (p*q*r).primeFactors={p,q,r} := by
  rw [Nat.primeFactors_mul (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
    Nat.primeFactors_mul hp.ne_zero hq.ne_zero,hp.primeFactors,hq.primeFactors,hr.primeFactors]
  ext z
  simp [or_assoc]

theorem roughTriple_marking_cover {N n : ℕ} {lam : ℝ} (hN : 1<N) (hn : n≤N)
    (htriple : roughTriple n) (hlam : (1 : ℝ)/3<lam) :
    1≤primeMarkSum lam N n := by
  classical
  obtain ⟨p,q,r,hp,hq,hr,hpq,hqr,hprod,hrough⟩ := htriple
  have hbound : p*q*r≤N := by simpa only [hprod] using hn
  have h := actual_prime_triple_marking_cover hN hp hq hr hbound hlam
  have heq : n.primeFactors={p,q,r} := by
    rw [←hprod]
    exact primeFactors_three hp hq hr
  simpa [primeMarkSum,heq,hpq.ne,hqr.ne,(hpq.trans hqr).ne,add_assoc] using h

def actualMarkedSum (s : Shell) (N : ℕ) (lam : ℝ) : ℝ := by
  classical
  exact ∑ n ∈ Finset.Icc 1 N,
    if badPair s N n then primeMarkSum lam N n*primeMarkSum lam N (N-n) else 0

theorem actualTripleCost_le_marked_sum (s : Shell) {N : ℕ} {lam : ℝ}
    (hN : 1<N) (hlam : (1 : ℝ)/3<lam) :
    actualTripleCost s N≤2*Real.log N*actualMarkedSum s N lam := by
  classical
  unfold actualTripleCost actualMarkedSum
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  split_ifs with hbad
  · have hnN := (Finset.mem_Icc.mp hn).2
    have hnmark := roughTriple_marking_cover hN hnN hbad.2.2.1 hlam
    have hmmark := roughTriple_marking_cover hN (Nat.sub_le N n) hbad.2.2.2 hlam
    have hmul : 1≤primeMarkSum lam N n*primeMarkSum lam N (N-n) := by
      nlinarith
    have hL : 0≤2*Real.log (N : ℝ) := by positivity
    calc
      _ ≤2*Real.log N := pair_log_cost_le_two_log hN hnN
      _ ≤2*Real.log N*(primeMarkSum lam N n*primeMarkSum lam N (N-n)) := by
        nlinarith
  · simp

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.actualTripleCost_le_marked_sum
