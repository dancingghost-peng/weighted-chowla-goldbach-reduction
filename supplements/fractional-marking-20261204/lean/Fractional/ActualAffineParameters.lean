import Fractional.ActualFiberSupport
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Int.GCD

/-! Canonical Bezout parameters and the literal shell interval of each
actual marked fiber. No sieve estimate is a premise. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.PublicSupplement.Fractional

def actualAffineA (N p u : ℕ) : ℤ := (N : ℤ)*Nat.gcdA p u
def actualAffineB (N p u : ℕ) : ℤ := (N : ℤ)*Nat.gcdB p u

theorem actualAffine_relation {N p u : ℕ} (hpu : p.Coprime u) :
    (p : ℤ)*actualAffineA N p u+(u : ℤ)*actualAffineB N p u=N := by
  have hg := Nat.gcd_eq_gcd_ab p u
  rw [hpu.gcd_eq_one] at hg
  dsimp [actualAffineA,actualAffineB]
  linear_combination -(N : ℤ)*hg

def actualAffineParameter (p u : ℕ) (A : ℤ) (n : ℕ) : ℤ :=
  ((n : ℤ)-(p : ℤ)*A)/((p : ℤ)*(u : ℤ))

theorem actualAffineParameter_representation {N p u n : ℕ} {A B : ℤ}
    (hpu : p.Coprime u) (hrel : (p : ℤ)*A+(u : ℤ)*B=N)
    (hpn : p∣n) (hun : (u : ℤ)∣(N : ℤ)-n) :
    (n : ℤ)=(p : ℤ)*(A+(u : ℤ)*actualAffineParameter p u A n) := by
  have hdp : (p : ℤ)∣(n : ℤ)-(p : ℤ)*A :=
    dvd_sub (Int.natCast_dvd_natCast.mpr hpn) (dvd_mul_right _ _)
  have hdu : (u : ℤ)∣(n : ℤ)-(p : ℤ)*A := by
    have he : (n : ℤ)-(p : ℤ)*A=(u : ℤ)*B-((N : ℤ)-n) := by linarith
    rw [he]
    exact dvd_sub (dvd_mul_right _ _) hun
  have hd := hpu.isCoprime.mul_dvd hdp hdu
  have hh := Int.ediv_mul_cancel hd
  dsimp [actualAffineParameter]
  linear_combination -hh

theorem actualFiber_affine_representations {s : Shell} {N p u n : ℕ}
    (hn : n∈actualFiberSet s N p u) :
    (n : ℤ)=(p : ℤ)*(actualAffineA N p u+
      (u : ℤ)*actualAffineParameter p u (actualAffineA N p u) n) ∧
    ((N-n : ℕ) : ℤ)=(u : ℤ)*(actualAffineB N p u-
      (p : ℤ)*actualAffineParameter p u (actualAffineA N p u) n) := by
  obtain ⟨hp,hu,hne,hpN,huN,hpn,hun⟩ := actualFiber_primes_admissible hn
  have hpu : p.Coprime u := (Nat.coprime_primes hp hu).mpr hne
  have hrel := actualAffine_relation (N:=N) hpu
  have hnN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
  have hun' : (u : ℤ)∣(N : ℤ)-n := by
    rw [← Nat.cast_sub hnN]
    exact Int.natCast_dvd_natCast.mpr hun
  have hrepr := actualAffineParameter_representation hpu hrel hpn hun'
  refine ⟨hrepr, ?_⟩
  rw [Nat.cast_sub hnN]
  linear_combination -hrel-hrepr

def actualAffineLowerReal (s : Shell) (N p u : ℕ) : ℝ :=
  (s.left*N-(p : ℝ)*(actualAffineA N p u : ℝ))/((p : ℝ)*u)

def actualAffineUpperReal (s : Shell) (N p u : ℕ) : ℝ :=
  (s.right*N-(p : ℝ)*(actualAffineA N p u : ℝ))/((p : ℝ)*u)

def actualAffineLeft (s : Shell) (N p u : ℕ) : ℤ :=
  ⌊actualAffineLowerReal s N p u⌋+1

def actualAffineRight (s : Shell) (N p u : ℕ) : ℤ :=
  ⌊actualAffineUpperReal s N p u⌋+1

theorem actualAffine_endpoints_order (s : Shell) {N p u : ℕ}
    (hN : 0<N) (hp : 0<p) (hu : 0<u) :
    actualAffineLeft s N p u≤actualAffineRight s N p u := by
  have hd : (0 : ℝ)<(p : ℝ)*u := by positivity
  have hh : actualAffineLowerReal s N p u≤actualAffineUpperReal s N p u := by
    unfold actualAffineLowerReal actualAffineUpperReal
    apply div_le_div_of_nonneg_right _ hd.le
    have hnn : (0 : ℝ)≤N := Nat.cast_nonneg N
    have hh := mul_le_mul_of_nonneg_right s.left_lt_right.le hnn
    linarith
  have hf := Int.floor_mono hh
  dsimp [actualAffineLeft,actualAffineRight]
  omega

theorem actualFiber_parameter_mem {s : Shell} {N p u n : ℕ}
    (hn : n∈actualFiberSet s N p u) :
    actualAffineParameter p u (actualAffineA N p u) n∈
      Finset.Ico (actualAffineLeft s N p u) (actualAffineRight s N p u) := by
  obtain ⟨hp,hu,hne,hpN,huN,hpn,hun⟩ := actualFiber_primes_admissible hn
  have hr := (actualFiber_affine_representations hn).1
  have hrR : (n : ℝ)=(p : ℝ)*((actualAffineA N p u : ℝ)+
      (u : ℝ)*(actualAffineParameter p u (actualAffineA N p u) n : ℝ)) := by
    exact_mod_cast hr
  have hshell := (Finset.mem_filter.mp hn).2.1.1
  have hd : (0 : ℝ)<(p : ℝ)*u :=
    mul_pos (by exact_mod_cast hp.pos) (by exact_mod_cast hu.pos)
  have hlo : actualAffineLowerReal s N p u<
      (actualAffineParameter p u (actualAffineA N p u) n : ℝ) := by
    apply (div_lt_iff₀ hd).mpr
    nlinarith [hshell.1]
  have hhi : (actualAffineParameter p u (actualAffineA N p u) n : ℝ)≤
      actualAffineUpperReal s N p u := by
    apply (le_div_iff₀ hd).mpr
    nlinarith [hshell.2]
  apply Finset.mem_Ico.mpr
  have hl := Int.floor_lt.mpr hlo
  have hh := Int.le_floor.mpr hhi
  exact ⟨by dsimp [actualAffineLeft]; omega,by dsimp [actualAffineRight]; omega⟩

theorem actualAffine_interval_length (s : Shell) {N p u : ℕ}
    (hp : 0<p) (hu : 0<u) :
    (actualAffineRight s N p u : ℝ)-actualAffineLeft s N p u≤
      shellLength s N/((p : ℝ)*u)+1 := by
  have hd : (0 : ℝ)<(p : ℝ)*u := by positivity
  have hlo := Int.lt_floor_add_one (actualAffineLowerReal s N p u)
  have hhi := Int.floor_le (actualAffineUpperReal s N p u)
  have he : actualAffineUpperReal s N p u-actualAffineLowerReal s N p u=
      shellLength s N/((p : ℝ)*u) := by
    unfold actualAffineUpperReal actualAffineLowerReal shellLength
    ring
  unfold actualAffineRight actualAffineLeft
  push_cast
  linarith

end GoldbachChowla.PublicSupplement.Fractional
