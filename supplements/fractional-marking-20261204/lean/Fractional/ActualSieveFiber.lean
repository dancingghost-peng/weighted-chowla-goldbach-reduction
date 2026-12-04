import Fractional.ActualAffineParameters
import Fractional.ActualRoughCoprime
import Fractional.AffineSieveApplication

/-! A finite upper sieve for the original marked fibers. The parameter
map, roughness, primorial coprimality and shell length are all derived
from the literal badPair definition. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.PublicSupplement.Fractional

theorem actualFiber_affine_kernel_dvd {s : Shell} {N p u n : ℕ}
    (hn : n∈actualFiberSet s N p u) :
    affineProductValue (actualAffineA N p u) (actualAffineB N p u) p u
      (actualAffineParameter p u (actualAffineA N p u) n) ∣ n*(N-n) := by
  have hr := actualFiber_affine_representations hn
  have hd : ((actualAffineA N p u+(u : ℤ)*actualAffineParameter p u (actualAffineA N p u) n)*
      (actualAffineB N p u-(p : ℤ)*actualAffineParameter p u (actualAffineA N p u) n)) ∣
        ((n*(N-n) : ℕ) : ℤ) := by
    refine ⟨(p : ℤ)*u, ?_⟩
    rw [Nat.cast_mul,hr.1,hr.2]
    ring
  exact Int.dvd_natCast.mp hd

theorem actualFiber_parameter_injective {s : Shell} {N p u : ℕ} :
    Set.InjOn (actualAffineParameter p u (actualAffineA N p u))
      (actualFiberSet s N p u : Set ℕ) := by
  intro n hn m hm heq
  have hnr := (actualFiber_affine_representations hn).1
  have hmr := (actualFiber_affine_representations hm).1
  rw [heq] at hnr
  have hh : (n : ℤ)=m := hnr.trans hmr.symm
  exact_mod_cast hh

theorem prime_intCast_zmod_ne_zero_of_level {p R ell : ℕ}
    (hp : p.Prime) (hRp : R<p) (hell : ell.Prime) (hellR : ell≤R) :
    ((p : ℤ) : ZMod ell)≠0 := by
  intro hz
  have hz' : (p : ZMod ell)=0 := by exact_mod_cast hz
  have hd := (ZMod.natCast_eq_zero_iff p ell).mp hz'
  have heq := (Nat.prime_dvd_prime_iff_eq hell hp).mp hd
  omega

theorem actualFiberCount_le_affine_sifted (s : Shell) {N p u R : ℕ}
    (hN : 0<N)
    (hR : (R : ℝ)<(interiorEta s*(N : ℝ))^((8 : ℝ)/25)) :
    actualFiberCount s N p u≤
      ∑ t∈Finset.Ico (actualAffineLeft s N p u) (actualAffineRight s N p u),
        if (primorial R).Coprime
          (affineProductValue (actualAffineA N p u) (actualAffineB N p u) p u t)
        then (1 : ℝ) else 0 := by
  let I := (Finset.Ico (actualAffineLeft s N p u) (actualAffineRight s N p u)).filter
    (fun t => (primorial R).Coprime
      (affineProductValue (actualAffineA N p u) (actualAffineB N p u) p u t))
  have hmap : Set.MapsTo (actualAffineParameter p u (actualAffineA N p u))
      (actualFiberSet s N p u : Set ℕ) (I : Set ℤ) := by
    intro n hn
    apply Finset.mem_filter.mpr
    refine ⟨actualFiber_parameter_mem hn, ?_⟩
    have hbad := (Finset.mem_filter.mp hn).2.1
    exact Nat.Coprime.of_dvd_right (actualFiber_affine_kernel_dvd hn)
      (badPair_coprime_primorial_product hN hbad hR)
  have hcard := Finset.card_le_card_of_injOn
    (actualAffineParameter p u (actualAffineA N p u)) hmap actualFiber_parameter_injective
  rw [actualFiberCount_eq_card]
  have hh : ((actualFiberSet s N p u).card : ℝ)≤I.card := by exact_mod_cast hcard
  have he : (I.card : ℝ)=
      ∑ t∈Finset.Ico (actualAffineLeft s N p u) (actualAffineRight s N p u),
        if (primorial R).Coprime
          (affineProductValue (actualAffineA N p u) (actualAffineB N p u) p u t)
        then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp only [I,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact hh.trans_eq he

theorem actualFiberCount_sieve_upper (s : Shell) (N R p u : ℕ)
    (hN : Even N) (hN0 : 0<N) (hR : 1≤R)
    (hrough : (R : ℝ)<(interiorEta s*(N : ℝ))^((8 : ℝ)/25)) :
    actualFiberCount s N p u≤
      (shellLength s N/((p : ℝ)*u)+1)/twoRootSelbergDenominator N R+
        (R : ℝ)^2*(1+Real.log R)^10 := by
  by_cases hempty : (actualFiberSet s N p u).Nonempty
  · obtain ⟨n,hn⟩ := hempty
    obtain ⟨hp,hu,hne,hpN,huN,hpn,hun⟩ := actualFiber_primes_admissible hn
    have hpu : p.Coprime u := (Nat.coprime_primes hp hu).mpr hne
    have hlevel := actualFiber_primes_above_level hN0 hn hrough
    have hs := affine_interval_sieve_upper N R hN hR
      (actualAffineLeft s N p u) (actualAffineRight s N p u)
      (actualAffineA N p u) (actualAffineB N p u) p u
      (actualAffine_endpoints_order s hN0 hp.pos hu.pos)
      (actualAffine_relation hpu)
      (fun ell hell hellR => prime_intCast_zmod_ne_zero_of_level hp hlevel.1 hell hellR)
      (fun ell hell hellR => prime_intCast_zmod_ne_zero_of_level hu hlevel.2 hell hellR)
    apply (actualFiberCount_le_affine_sifted s hN0 hrough).trans
    apply hs.trans
    exact add_le_add
      (div_le_div_of_nonneg_right (actualAffine_interval_length s hp.pos hu.pos)
        (twoRootSelbergDenominator_nonneg hN)) le_rfl
  · have he : actualFiberCount s N p u=0 := by
      rw [actualFiberCount_eq_card,Finset.not_nonempty_iff_eq_empty.mp hempty]
      simp
    rw [he]
    have hlen : 0≤shellLength s N := (shellLength_pos s hN0).le
    have hden := twoRootSelbergDenominator_nonneg (N:=N) (R:=R) hN
    positivity

theorem actualFiberCount_sieve_upper_absorbed (s : Shell) (N R p u : ℕ)
    (hN : Even N) (hN0 : 0<N) (hR : 1≤R)
    (hrough : (R : ℝ)<(interiorEta s*(N : ℝ))^((8 : ℝ)/25)) :
    actualFiberCount s N p u≤
      (shellLength s N/((p : ℝ)*u))/twoRootSelbergDenominator N R+
        2*((R : ℝ)^2*(1+Real.log R)^10) := by
  have hRreal : (1 : ℝ)≤R := by exact_mod_cast hR
  have ha : (1 : ℝ)≤(R : ℝ)^2 := one_le_pow₀ hRreal
  have hb : (1 : ℝ)≤(1+Real.log R)^10 :=
    one_le_pow₀ (by linarith [Real.log_nonneg hRreal])
  have hE : (1 : ℝ)≤(R : ℝ)^2*(1+Real.log R)^10 := by
    simpa only [one_mul] using mul_le_mul ha hb (by norm_num : (0 : ℝ)≤1)
      (by linarith : (0 : ℝ)≤(R : ℝ)^2)
  have hG := one_le_twoRootSelbergDenominator (N:=N) hN hR
  have hGpos : 0<twoRootSelbergDenominator N R := by linarith
  have hinv : 1/twoRootSelbergDenominator N R≤1 := (div_le_one hGpos).mpr hG
  have hs := actualFiberCount_sieve_upper s N R p u hN hN0 hR hrough
  rw [add_div] at hs
  linarith

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.actualFiberCount_sieve_upper
#print axioms GoldbachChowla.PublicSupplement.Fractional.actualFiberCount_sieve_upper_absorbed
