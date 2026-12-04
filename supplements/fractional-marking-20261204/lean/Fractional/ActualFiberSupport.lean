import Fractional.ActualFibers

/-! Arithmetic support restrictions of the original marked fibers. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.PublicSupplement.Fractional

theorem roughTriple_pos {n : ℕ} (hn : roughTriple n) : 0<n := by
  obtain ⟨p,q,r,hp,hq,hr,hpq,hqr,hprod,hrough⟩ := hn
  rw [←hprod]
  exact Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos

theorem roughTriple_prime_lower {n p : ℕ} (hn : roughTriple n) (hp : p∈n.primeFactors) :
    (n : ℝ)^((8 : ℝ)/25)≤p := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hbc,hprod,hrough⟩ := hn
  have heq : n.primeFactors={a,b,c} := by
    rw [←hprod]
    exact primeFactors_three ha hb hc
  rw [heq] at hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · exact hrough.1
  · exact hrough.2.1
  · exact hrough.2.2

theorem actualFiber_primes_admissible {s : Shell} {N n p u : ℕ}
    (hn : n∈actualFiberSet s N p u) :
    p.Prime ∧ u.Prime ∧ p≠u ∧ ¬p∣N ∧ ¬u∣N ∧ p∣n ∧ u∣N-n := by
  obtain ⟨hnN,hbad,hpn,hum⟩ := Finset.mem_filter.mp hn
  have hp := Nat.prime_of_mem_primeFactors hpn
  have hu := Nat.prime_of_mem_primeFactors hum
  have hpd := Nat.dvd_of_mem_primeFactors hpn
  have hud := Nat.dvd_of_mem_primeFactors hum
  have hpN : ¬p∣N := hp.coprime_iff_not_dvd.mp
    (Nat.Coprime.of_dvd_left hpd hbad.2.1)
  have huN : ¬u∣N := hu.coprime_iff_not_dvd.mp
    (Nat.Coprime.of_dvd_left hud (badPair_coprime_partner hbad))
  have hne : p≠u := by
    intro heq
    subst u
    have hsum := Nat.dvd_add hpd hud
    rw [Nat.add_sub_of_le (Finset.mem_Icc.mp hnN).2] at hsum
    exact hpN hsum
  exact ⟨hp,hu,hne,hpN,huN,hpd,hud⟩

def interiorEta (s : Shell) : ℝ := min s.left (1-s.right)

theorem interiorEta_pos (s : Shell) : 0 < interiorEta s :=
  lt_min s.left_pos (sub_pos.mpr s.right_lt_one)

theorem badPair_interior_lower {s : Shell} {N n : ℕ} (hbad : badPair s N n)
    (hN : 0<N) :
    interiorEta s*(N : ℝ)≤n ∧ interiorEta s*(N : ℝ)≤(N-n : ℕ) := by
  have hNp : (0 : ℝ)<N := by exact_mod_cast hN
  have hnN := (badPair_lt_target hN hbad).le
  have hηl : interiorEta s≤s.left := min_le_left _ _
  have hηr : interiorEta s≤1-s.right := min_le_right _ _
  have hl := mul_le_mul_of_nonneg_right hηl hNp.le
  have hr := mul_le_mul_of_nonneg_right hηr hNp.le
  rw [Nat.cast_sub hnN]
  exact ⟨hl.trans hbad.1.1.le,by nlinarith [hbad.1.2]⟩

theorem roughTriple_prime_log_lower {N n p : ℕ} (hN : 1<N)
    (hn : roughTriple n) (hp : p∈n.primeFactors) :
    ((8 : ℝ)/25)*Real.log n/Real.log N≤Real.log p/Real.log N := by
  have hnp : (0 : ℝ)<n := by exact_mod_cast roughTriple_pos hn
  have hpp : (0 : ℝ)<p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hnp _) (roughTriple_prime_lower hn hp)
  rw [Real.log_rpow hnp] at hlog
  exact div_le_div_of_nonneg_right hlog (Real.log_pos (by exact_mod_cast hN)).le

theorem actualFiber_rough_lower {s : Shell} {N n p u : ℕ}
    (hn : n∈actualFiberSet s N p u) :
    (n : ℝ)^((8 : ℝ)/25)≤p ∧ ((N-n : ℕ) : ℝ)^((8 : ℝ)/25)≤u := by
  obtain ⟨hnN,hbad,hpn,hum⟩ := Finset.mem_filter.mp hn
  exact ⟨roughTriple_prime_lower hbad.2.2.1 hpn,roughTriple_prime_lower hbad.2.2.2 hum⟩

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.actualFiber_primes_admissible
#print axioms GoldbachChowla.PublicSupplement.Fractional.actualFiber_rough_lower
