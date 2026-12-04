import Fractional.ActualMarking

/-! Exact rearrangement of the original marked cost into its actual
prime-pair fibers. No sieve bound or asymptotic is used. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.PublicSupplement.Fractional

def outerPrimes (N : ℕ) : Finset ℕ := (Finset.Icc 1 N).filter Nat.Prime

theorem primeFactors_subset_outer {N n : ℕ} (hn : n≤N) :
    n.primeFactors⊆outerPrimes N := by
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨hprime.pos,(Nat.le_of_mem_primeFactors hp).trans hn⟩,hprime⟩

theorem primeMarkSum_eq_outer {N n : ℕ} (hn : n≤N) (lam : ℝ) :
    primeMarkSum lam N n=∑ p∈outerPrimes N,
      if p∈n.primeFactors then hingeWeight lam (Real.log p/Real.log N) else 0 := by
  have hsub := primeFactors_subset_outer hn
  unfold primeMarkSum
  calc
    _ =∑ p∈n.primeFactors,
        if p∈n.primeFactors then hingeWeight lam (Real.log p/Real.log N) else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      exact (ite_eq_left hp).symm
    _ =_ := Finset.sum_subset hsub (fun p hp hnot => ite_eq_right hnot)

def actualFiberCount (s : Shell) (N p u : ℕ) : ℝ :=
  ∑ n∈Finset.Icc 1 N,
    if badPair s N n ∧ p∈n.primeFactors ∧ u∈(N-n).primeFactors then (1 : ℝ) else 0

def actualFiberSet (s : Shell) (N p u : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n =>
    badPair s N n ∧ p∈n.primeFactors ∧ u∈(N-n).primeFactors)

theorem actualFiberCount_eq_card (s : Shell) (N p u : ℕ) :
    actualFiberCount s N p u=(actualFiberSet s N p u).card := by
  unfold actualFiberCount actualFiberSet
  rw [← Finset.sum_filter]
  simp

def actualWeightedFibers (s : Shell) (N : ℕ) (lam : ℝ) : ℝ :=
  ∑ p∈outerPrimes N,∑ u∈outerPrimes N,
    hingeWeight lam (Real.log p/Real.log N)*hingeWeight lam (Real.log u/Real.log N)*
      actualFiberCount s N p u

theorem actualMarkedSum_eq_weighted_fibers (s : Shell) (N : ℕ) (lam : ℝ) :
    actualMarkedSum s N lam=actualWeightedFibers s N lam := by
  have hrow : ∀ n∈Finset.Icc 1 N,
      (if badPair s N n then primeMarkSum lam N n*primeMarkSum lam N (N-n) else 0)=
      ∑ p∈outerPrimes N,∑ u∈outerPrimes N,
        hingeWeight lam (Real.log p/Real.log N)*hingeWeight lam (Real.log u/Real.log N)*
          (if badPair s N n ∧ p∈n.primeFactors ∧ u∈(N-n).primeFactors then (1 : ℝ) else 0) := by
    intro n hn
    by_cases hbad : badPair s N n
    · rw [ite_eq_left hbad,primeMarkSum_eq_outer (Finset.mem_Icc.mp hn).2,
        primeMarkSum_eq_outer (Nat.sub_le N n),Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      by_cases hpn : p∈n.primeFactors <;>
        by_cases hum : u∈(N-n).primeFactors <;> simp [hbad,hpn,hum]
    · simp [hbad]
  unfold actualMarkedSum actualWeightedFibers
  calc
    _ =∑ n∈Finset.Icc 1 N,∑ p∈outerPrimes N,∑ u∈outerPrimes N,
        hingeWeight lam (Real.log p/Real.log N)*hingeWeight lam (Real.log u/Real.log N)*
          (if badPair s N n ∧ p∈n.primeFactors ∧ u∈(N-n).primeFactors then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl hrow
    _ =∑ p∈outerPrimes N,∑ u∈outerPrimes N,∑ n∈Finset.Icc 1 N,
        hingeWeight lam (Real.log p/Real.log N)*hingeWeight lam (Real.log u/Real.log N)*
          (if badPair s N n ∧ p∈n.primeFactors ∧ u∈(N-n).primeFactors then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_comm]
    _ =_ := by simp only [actualFiberCount,Finset.mul_sum]

theorem actualTripleCost_le_weighted_fibers (s : Shell) {N : ℕ} {lam : ℝ}
    (hN : 1<N) (hlam : (1 : ℝ)/3<lam) :
    actualTripleCost s N≤2*Real.log N*actualWeightedFibers s N lam := by
  rw [← actualMarkedSum_eq_weighted_fibers]
  exact actualTripleCost_le_marked_sum s hN hlam

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.actualMarkedSum_eq_weighted_fibers
#print axioms GoldbachChowla.PublicSupplement.Fractional.actualTripleCost_le_weighted_fibers
