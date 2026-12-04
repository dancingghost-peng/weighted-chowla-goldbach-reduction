/-
Adapted from sushaan-k/erdos-straus-lean (Apache-2.0).
Exact source hashes and license: third_party/PrimeMertens/PROVENANCE.json.
Only the elementary prime Mertens proof closure is used.
-/
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Tactic

namespace GoldbachChowla.PrimeHarmonic

open Filter Finset Real MeasureTheory
open scoped BigOperators ArithmeticFunction Topology

/-- The set of primes `p ≤ x`. -/
def primesUpTo (x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter Nat.Prime

@[simp]
theorem mem_primesUpTo {p x : ℕ} : p ∈ primesUpTo x ↔ p.Prime ∧ p ≤ x := by
  simp [primesUpTo, and_comm]

theorem primesUpTo_eq_empty_of_le_one {x : ℕ} (hx : x ≤ 1) : primesUpTo x = ∅ := by
  ext p
  simp only [mem_primesUpTo, Finset.notMem_empty, iff_false]
  intro hp'
  have hp2 := hp'.1.two_le
  omega

/-- The sum `∑_{p ≤ x} 1/p`. -/
noncomputable def primeReciprocalSum (x : ℕ) : ℝ :=
  (primesUpTo x).sum fun p => 1 / (p : ℝ)

noncomputable def psi (x : ℝ) : ℝ := ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n

theorem psi_le {x : ℝ} (hx : 0 ≤ x) :
    psi x ≤ (Real.log 4 + 4) * x := by
  have hset : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  simpa only [psi, Chebyshev.psi, hset] using Chebyshev.psi_le_const_mul_self hx

/-- Grouping the prime powers `p^k ≤ N` according to the prime `p`. -/
theorem sum_vonMangoldt_mul (N : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, Λ n * f n =
      ∑ p ∈ primesUpTo N, log p * ∑ k ∈ Icc 1 (Nat.log p N), f (p ^ k) := by
  classical
  have hrestrict : ∑ n ∈ Icc 1 N, Λ n * f n =
      ∑ n ∈ (Icc 1 N).filter IsPrimePow, log (n.minFac : ℝ) * f n := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    rw [ArithmeticFunction.vonMangoldt_apply]
    split_ifs <;> simp
  have hmaps : ∀ n ∈ (Icc 1 N).filter IsPrimePow, n.minFac ∈ primesUpTo N := by
    intro n hn
    obtain ⟨hnI, hpow⟩ := mem_filter.mp hn
    obtain ⟨h1n, hnN⟩ := mem_Icc.mp hnI
    exact mem_primesUpTo.mpr ⟨Nat.minFac_prime hpow.ne_one,
      (Nat.minFac_le (by omega)).trans hnN⟩
  rw [hrestrict, ← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hpp, hpN⟩ := mem_primesUpTo.mp hp
  have hN0 : N ≠ 0 := by have := hpp.two_le; omega
  have hfib : ((Icc 1 N).filter IsPrimePow).filter (fun n => n.minFac = p) =
      (Icc 1 (Nat.log p N)).image (fun k => p ^ k) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨⟨_, hnN⟩, hpow⟩, hmin⟩
      obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpow
      rw [hq.pow_minFac hk.ne'] at hmin
      subst hmin
      exact ⟨k, ⟨hk, Nat.le_log_of_pow_le hq.one_lt hnN⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hkN⟩, rfl⟩
      refine ⟨⟨⟨Nat.one_le_pow _ _ hpp.pos,
        (Nat.pow_le_pow_right hpp.pos hkN).trans (Nat.pow_log_le_self p hN0)⟩,
        hpp.isPrimePow.pow (by omega)⟩, hpp.pow_minFac (by omega)⟩
  have hcongr : ∀ n ∈ ((Icc 1 N).filter IsPrimePow).filter (fun n => n.minFac = p),
      log (n.minFac : ℝ) * f n = log p * f n := by
    intro n hn
    rw [(mem_filter.mp hn).2]
  rw [Finset.sum_congr rfl hcongr, hfib, Finset.sum_image, Finset.mul_sum]
  intro x _ y _ hxy
  exact Nat.pow_right_injective hpp.two_le hxy


end GoldbachChowla.PrimeHarmonic
