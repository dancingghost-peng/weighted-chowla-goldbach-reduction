import Fractional.IntervalRootError
import Fractional.SelbergWeightBound
import Mathlib.NumberTheory.Primorial

/-! A concrete BoundingSieve whose density is the actual affine CRT density.
The denominator is the literal two-root denominator from UniformSieve. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.PublicSupplement.Fractional
open ArithmeticFunction BoundingSieve

def twoRootDensity (N : ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun ell => (twoRootCount N ell : ℝ)/(ell : ℝ))

theorem twoRootDensity_prime (N ell : ℕ) (hell : ell.Prime) :
    twoRootDensity N ell = (twoRootCount N ell : ℝ)/(ell : ℝ) := by
  simp [twoRootDensity, ArithmeticFunction.prodPrimeFactors_apply hell.ne_zero,
    hell.primeFactors]

theorem twoRootDensity_squarefree (N q : ℕ) (hq : Squarefree q) :
    twoRootDensity N q = (∏ ell ∈ q.primeFactors, (twoRootCount N ell : ℝ))/(q : ℝ) := by
  rw [twoRootDensity, ArithmeticFunction.prodPrimeFactors_apply hq.ne_zero,
    Finset.prod_div_distrib]
  congr 1
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hq]

def twoRootSieve (N R : ℕ) (hN : Even N) : BoundingSieve where
  support := ∅
  prodPrimes := primorial R
  prodPrimes_squarefree := squarefree_primorial R
  weights := fun _ => 0
  weights_nonneg := fun _ => le_rfl
  totalMass := 0
  nu := twoRootDensity N
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := by
    intro ell hell hd
    rw [twoRootDensity_prime N ell hell]
    exact div_pos (by exact_mod_cast twoRootCount_pos N ell) (by exact_mod_cast hell.pos)
  nu_lt_one_of_prime := by
    intro ell hell hd
    rw [twoRootDensity_prime N ell hell]
    exact (div_lt_one (by exact_mod_cast hell.pos)).mpr
      (by exact_mod_cast twoRootCount_lt_prime hN hell)

theorem twoRootSieve_local_weight_bound (N R : ℕ) (hN : Even N)
    (ell : ℕ) (hell : ell.Prime) :
    (1-(twoRootSieve N R hN).nu ell)⁻¹ ≤ 3 := by
  change (1-twoRootDensity N ell)⁻¹ ≤ 3
  rw [twoRootDensity_prime N ell hell]
  have helpos : (0 : ℝ) < ell := by exact_mod_cast hell.pos
  have hlt : (twoRootCount N ell : ℝ) < ell :=
    by exact_mod_cast twoRootCount_lt_prime hN hell
  have hdenpos : 0 < 1-(twoRootCount N ell : ℝ)/(ell : ℝ) :=
    sub_pos.mpr ((div_lt_one helpos).mpr hlt)
  rw [inv_eq_one_div]
  apply (div_le_iff₀ hdenpos).mpr
  by_cases hd : ell ∣ N
  · have hle : (2 : ℝ) ≤ ell := by exact_mod_cast hell.two_le
    simp only [twoRootCount, hd, if_true, Nat.cast_one]
    field_simp
    nlinarith
  · have hne : ell ≠ 2 := fun he => hd (he ▸ hN.two_dvd)
    have hle : (3 : ℝ) ≤ ell := by
      have hnat := hell.two_le
      exact_mod_cast (show 3 ≤ ell by omega)
    simp only [twoRootCount, hd, if_false, Nat.cast_ofNat]
    field_simp
    nlinarith

theorem twoRootSieve_selbergTerm (N R d : ℕ) (hN : Even N)
    (hd : d ∣ primorial R) :
    (twoRootSieve N R hN).selbergTerms d = twoRootSelbergTerm N d := by
  have hsq : Squarefree d := (squarefree_primorial R).squarefree_of_dvd hd
  rw [BoundingSieve.selbergTerms_apply, twoRootSelbergTerm, if_pos hsq]
  change twoRootDensity N d * _ = _
  rw [twoRootDensity, ArithmeticFunction.prodPrimeFactors_apply hsq.ne_zero,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro ell hell
  have hprime := Nat.prime_of_mem_primeFactors hell
  change _ * (1-twoRootDensity N ell)⁻¹ = _
  rw [twoRootDensity_prime N ell hprime]
  unfold twoRootSelbergLocal
  have hel : (ell : ℝ) ≠ 0 := by exact_mod_cast hprime.ne_zero
  have hsub : (ell : ℝ)-(twoRootCount N ell : ℝ) ≠ 0 :=
    (sub_pos.mpr (by exact_mod_cast twoRootCount_lt_prime hN hprime)).ne'
  field_simp

theorem twoRootSieve_denominator (N R : ℕ) (hN : Even N) :
    finiteDenominator (twoRootSieve N R hN) R = twoRootSelbergDenominator N R := by
  let S := levelDivisors (twoRootSieve N R hN) R
  have hsub : S ⊆ Finset.Icc 1 R := by
    intro d hd
    have hd' := Finset.mem_filter.mp hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd'.1, hd'.2⟩
  change (∑ d ∈ S, (twoRootSieve N R hN).selbergTerms d) = _
  calc
    _ = ∑ d ∈ S, twoRootSelbergTerm N d := by
      apply Finset.sum_congr rfl
      intro d hd
      exact twoRootSieve_selbergTerm N R d hN
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)
    _ = twoRootSelbergDenominator N R := by
      unfold twoRootSelbergDenominator
      apply Finset.sum_subset hsub
      intro d hd hnot
      have hnsq : ¬Squarefree d := by
        intro hsq
        apply hnot
        have hdR := (Finset.mem_Icc.mp hd).2
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨hsq.dvd_primorial.trans (primorial_dvd_primorial hdR), primorial_ne_zero R⟩, hdR⟩
      simp only [twoRootSelbergTerm, if_neg hnsq]

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.twoRootSieve_denominator
#print axioms GoldbachChowla.PublicSupplement.Fractional.twoRootSieve_local_weight_bound
