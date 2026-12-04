import Fractional.ActualFiberSupport
import Mathlib.NumberTheory.Primorial

/-! The original rough triples survive the literal primorial sieve at
every level strictly below their smallest permitted prime factor. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.PublicSupplement.Fractional

theorem roughTriple_coprime_primorial {n R : ℕ} (hn : roughTriple n)
    (hR : (R : ℝ)<(n : ℝ)^((8 : ℝ)/25)) :
    (primorial R).Coprime n := by
  by_contra hc
  obtain ⟨ell,hell,hellP,helln⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hellR := hell.dvd_primorial_iff.mp hellP
  have hmem : ell∈n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hell,helln,(roughTriple_pos hn).ne'⟩
  have hlo := roughTriple_prime_lower hn hmem
  have hh : (ell : ℝ)≤R := by exact_mod_cast hellR
  linarith

theorem badPair_rough_level {s : Shell} {N n R : ℕ} (hN : 0<N)
    (hbad : badPair s N n)
    (hR : (R : ℝ)<(interiorEta s*(N : ℝ))^((8 : ℝ)/25)) :
    (R : ℝ)<(n : ℝ)^((8 : ℝ)/25) ∧
      (R : ℝ)<((N-n : ℕ) : ℝ)^((8 : ℝ)/25) := by
  have hlow := badPair_interior_lower hbad hN
  have hη : 0 ≤ interiorEta s*(N : ℝ) :=
    mul_nonneg (interiorEta_pos s).le (Nat.cast_nonneg N)
  exact ⟨hR.trans_le (Real.rpow_le_rpow hη hlow.1 (by norm_num)),
    hR.trans_le (Real.rpow_le_rpow hη hlow.2 (by norm_num))⟩

theorem badPair_coprime_primorial_product {s : Shell} {N n R : ℕ} (hN : 0<N)
    (hbad : badPair s N n)
    (hR : (R : ℝ)<(interiorEta s*(N : ℝ))^((8 : ℝ)/25)) :
    (primorial R).Coprime (n*(N-n)) := by
  have hr := badPair_rough_level hN hbad hR
  have hn := roughTriple_coprime_primorial hbad.2.2.1 hr.1
  have hm := roughTriple_coprime_primorial hbad.2.2.2 hr.2
  exact hn.mul_right hm

theorem actualFiber_primes_above_level {s : Shell} {N n p u R : ℕ} (hN : 0<N)
    (hn : n∈actualFiberSet s N p u)
    (hR : (R : ℝ)<(interiorEta s*(N : ℝ))^((8 : ℝ)/25)) :
    R<p ∧ R<u := by
  have hbad := (Finset.mem_filter.mp hn).2.1
  have hr := badPair_rough_level hN hbad hR
  have hp := actualFiber_rough_lower hn
  have hpr : (R : ℝ)<p := hr.1.trans_le hp.1
  have hur : (R : ℝ)<u := hr.2.trans_le hp.2
  exact ⟨by exact_mod_cast hpr,by exact_mod_cast hur⟩

end GoldbachChowla.PublicSupplement.Fractional
