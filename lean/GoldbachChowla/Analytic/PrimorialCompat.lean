import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Squarefree

/-! Finite prime-set and primorial facts needed to reuse the existing local
totient proofs on the project's pinned Mathlib version. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

def paperPrimesLE (H : ℕ) : Finset ℕ := (Finset.Icc 2 H).filter Nat.Prime

theorem mem_paperPrimesLE (H p : ℕ) : p ∈ paperPrimesLE H ↔ p.Prime ∧ p ≤ H := by
  simp only [paperPrimesLE, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hpH⟩, hp⟩
    exact ⟨hp, hpH⟩
  · rintro ⟨hp, hpH⟩
    exact ⟨⟨hp.two_le, hpH⟩, hp⟩

theorem paper_prime_of_mem_primesLE {H p : ℕ} (hp : p ∈ paperPrimesLE H) : p.Prime :=
  ((mem_paperPrimesLE H p).mp hp).1

theorem paper_two_le_of_mem_primesLE {H p : ℕ} (hp : p ∈ paperPrimesLE H) : 2 ≤ p :=
  (paper_prime_of_mem_primesLE hp).two_le

theorem paper_le_of_mem_primesLE {H p : ℕ} (hp : p ∈ paperPrimesLE H) : p ≤ H :=
  ((mem_paperPrimesLE H p).mp hp).2

theorem primorial_eq_prod_paperPrimesLE (H : ℕ) :
    primorial H = ∏ p ∈ paperPrimesLE H, p := by
  unfold primorial
  apply Finset.prod_congr
  · ext p
    constructor
    · intro hp
      obtain ⟨hpRange, hprime⟩ := Finset.mem_filter.mp hp
      exact (mem_paperPrimesLE H p).mpr ⟨hprime, by
        have := Finset.mem_range.mp hpRange
        omega⟩
    · intro hp
      obtain ⟨hprime, hpH⟩ := (mem_paperPrimesLE H p).mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime⟩
  · intro _ _
    rfl

theorem primorial_ne_zero (H : ℕ) : primorial H ≠ 0 := (primorial_pos H).ne'

theorem primeFactors_primorial (H : ℕ) : (primorial H).primeFactors = paperPrimesLE H := by
  rw [primorial_eq_prod_paperPrimesLE]
  exact Nat.primeFactors_prod (fun _ hp => paper_prime_of_mem_primesLE hp)

theorem squarefree_primorial (H : ℕ) : Squarefree (primorial H) := by
  rw [primorial_eq_prod_paperPrimesLE]
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (paper_prime_of_mem_primesLE hp)
        (paper_prime_of_mem_primesLE hq)).mpr hpq)
  · intro p hp
    exact (paper_prime_of_mem_primesLE hp).squarefree

theorem primorial_dvd_primorial {H K : ℕ} (hHK : H ≤ K) : primorial H ∣ primorial K := by
  rw [primorial_eq_prod_paperPrimesLE, primorial_eq_prod_paperPrimesLE]
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨hprime, hpH⟩ := (mem_paperPrimesLE H p).mp hp
  exact (mem_paperPrimesLE K p).mpr ⟨hprime, hpH.trans hHK⟩

theorem squarefree_dvd_primorial {n : ℕ} (hn : Squarefree n) : n ∣ primorial n := by
  nth_rw 1 [← Nat.prod_primeFactors_of_squarefree hn]
  rw [primorial_eq_prod_paperPrimesLE]
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨hprime, hpn, _⟩ := Nat.mem_primeFactors.mp hp
  exact (mem_paperPrimesLE n p).mpr ⟨hprime, Nat.le_of_dvd hn.ne_zero.bot_lt hpn⟩

end GoldbachChowla
