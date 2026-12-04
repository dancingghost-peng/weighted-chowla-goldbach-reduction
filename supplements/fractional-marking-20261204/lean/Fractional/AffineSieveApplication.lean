import Fractional.TwoRootFiniteSieve
import Fractional.SelbergError
import Fractional.TauSixBound

/-! A concrete finite affine upper sieve with a literal arithmetic error.
All CRT and interval remainder estimates are proved in the imported files. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.PublicSupplement.Fractional
open BoundingSieve

def affineIntervalSieve (N R : ℕ) (hN : Even N) (a b A B p u : ℤ) : BoundingSieve :=
  indexedSieve (twoRootSieve N R hN) (Finset.Ico a b) (affineProductValue A B p u)
    (fun _ => 1) (fun _ => by norm_num) ((b : ℝ)-a)

theorem twoRootProduct_le_twoPower (N q : ℕ) :
    (∏ ell ∈ q.primeFactors, (twoRootCount N ell : ℝ)) ≤
      (2 : ℝ)^q.primeFactors.card := by
  calc
    _ ≤ ∏ _ell ∈ q.primeFactors, (2 : ℝ) := by
      apply Finset.prod_le_prod₀
      · intro ell hell
        exact Nat.cast_nonneg _
      · intro ell hell
        exact_mod_cast twoRootCount_le_two N ell
    _ = _ := by simp

theorem primeFactors_card_lcm_le {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    (d.lcm e).primeFactors.card ≤ d.primeFactors.card+e.primeFactors.card := by
  calc
    _ ≤ (d*e).primeFactors.card := Finset.card_le_card
      (Nat.primeFactors_mono (Nat.lcm_dvd_mul d e) (mul_ne_zero hd he))
    _ = (d.primeFactors ∪ e.primeFactors).card := by rw [Nat.primeFactors_mul hd he]
    _ ≤ _ := Finset.card_union_le _ _

theorem affineIntervalSieve_rem (N R : ℕ) (hN : Even N) (a b A B p u : ℤ)
    (hab : a ≤ b) (hrelation : p*A+u*B = N)
    (hp : ∀ ell, ell.Prime → ell ≤ R → (p : ZMod ell) ≠ 0)
    (hu : ∀ ell, ell.Prime → ell ≤ R → (u : ZMod ell) ≠ 0)
    (q : ℕ) (hq : q ∣ primorial R) :
    |(affineIntervalSieve N R hN a b A B p u).rem q| ≤
      ∏ ell ∈ q.primeFactors, (twoRootCount N ell : ℝ) := by
  have hsq : Squarefree q := (squarefree_primorial R).squarefree_of_dvd hq
  have hlocal (ell : ℕ) (hell : ell ∈ q.primeFactors) : ell.Prime ∧ ell ≤ R := by
    have hprime := Nat.prime_of_mem_primeFactors hell
    exact ⟨hprime, hprime.dvd_primorial_iff.mp ((Nat.dvd_of_mem_primeFactors hell).trans hq)⟩
  have hc := affine_interval_twoRoot_error a b A B p u q N hsq hab hrelation
    (fun ell hell => hp ell (hlocal ell hell).1 (hlocal ell hell).2)
    (fun ell hell => hu ell (hlocal ell hell).1 (hlocal ell hell).2)
  unfold BoundingSieve.rem affineIntervalSieve
  rw [indexed_multSum]
  change |(∑ t ∈ Finset.Ico a b, if q ∣ affineProductValue A B p u t then (1 : ℝ) else 0) -
    twoRootDensity N q*((b : ℝ)-a)| ≤ _
  rw [twoRootDensity_squarefree N q hsq, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  simpa only [div_mul_eq_mul_div, mul_div_assoc] using hc

theorem affineIntervalSieve_double_rem (N R : ℕ) (hN : Even N) (a b A B p u : ℤ)
    (hab : a ≤ b) (hrelation : p*A+u*B = N)
    (hp : ∀ ell, ell.Prime → ell ≤ R → (p : ZMod ell) ≠ 0)
    (hu : ∀ ell, ell.Prime → ell ≤ R → (u : ZMod ell) ≠ 0)
    (d : ℕ) (hd : d ∈ (primorial R).divisors)
    (e : ℕ) (he : e ∈ (primorial R).divisors) :
    |(affineIntervalSieve N R hN a b A B p u).rem (d.lcm e)| ≤
      (2 : ℝ)^(d.primeFactors.card+e.primeFactors.card) := by
  have hq : d.lcm e ∣ primorial R := Nat.lcm_dvd_iff.mpr
    ⟨Nat.dvd_of_mem_divisors hd, Nat.dvd_of_mem_divisors he⟩
  exact ((affineIntervalSieve_rem N R hN a b A B p u hab hrelation hp hu _ hq).trans
    (twoRootProduct_le_twoPower N _)).trans
      (pow_le_pow_right₀ (by norm_num) (primeFactors_card_lcm_le
        (Nat.pos_of_mem_divisors hd).ne' (Nat.pos_of_mem_divisors he).ne'))

theorem affine_interval_sieve_upper (N R : ℕ) (hN : Even N) (hR : 1 ≤ R)
    (a b A B p u : ℤ) (hab : a ≤ b) (hrelation : p*A+u*B = N)
    (hp : ∀ ell, ell.Prime → ell ≤ R → (p : ZMod ell) ≠ 0)
    (hu : ∀ ell, ell.Prime → ell ≤ R → (u : ZMod ell) ≠ 0) :
    (∑ t ∈ Finset.Ico a b,
      if (primorial R).Coprime (affineProductValue A B p u t) then (1 : ℝ) else 0) ≤
      ((b : ℝ)-a)/twoRootSelbergDenominator N R +
        (R : ℝ)^2*(1+Real.log R)^10 := by
  let s := affineIntervalSieve N R hN a b A B p u
  have hlocal : ∀ ell, ell.Prime → ell ∣ s.prodPrimes → (1-s.nu ell)⁻¹ ≤ 3 := by
    intro ell hell hd
    exact twoRootSieve_local_weight_bound N R hN ell hell
  have he := selberg_error_le_sixPower s (minimizingWeight s R) R
    (minimizingWeight_zero_above s R)
    (minimizingWeight_abs_le_three_pow s R hR hlocal)
    (affineIntervalSieve_double_rem N R hN a b A B p u hab hrelation hp hu)
  have hs := squarefree_sixPower_sum (levelDivisors s R) R
    (by intro d hd; have hh := Finset.mem_filter.mp hd
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hh.1, hh.2⟩)
    (by intro d hd; exact s.squarefree_of_dvd_prodPrimes
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1))
  have hsq : (∑ d ∈ levelDivisors s R, (6 : ℝ)^d.primeFactors.card)^2 ≤
      (R : ℝ)^2*(1+Real.log R)^10 := by
    calc
      _ ≤ ((R : ℝ)*(1+Real.log R)^5)^2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg (fun d hd => by positivity)) hs 2
      _ = _ := by ring
  have hmain := siftedSum_le_optimized_finite s R hR
  have hden : finiteDenominator s R = twoRootSelbergDenominator N R :=
    twoRootSieve_denominator N R hN
  rw [hden] at hmain
  have hbound := hmain.trans (add_le_add le_rfl (he.trans hsq))
  have hsift : s.siftedSum = ∑ t ∈ Finset.Ico a b,
      if (primorial R).Coprime (affineProductValue A B p u t) then (1 : ℝ) else 0 :=
    indexed_siftedSum (twoRootSieve N R hN) (Finset.Ico a b)
      (affineProductValue A B p u) (fun _ => 1) (fun _ => by norm_num) ((b : ℝ)-a)
  rw [hsift] at hbound
  exact hbound

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.affine_interval_sieve_upper
