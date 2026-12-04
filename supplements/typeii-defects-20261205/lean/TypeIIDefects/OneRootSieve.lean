import TypeIIDefects.ActualTypeII
import Fractional.IndexedSieve
import Fractional.IntervalResidueError
import Fractional.SelbergError
import Fractional.TauSixBound
import Mathlib.NumberTheory.Primorial

/-! The ordinary one-root upper sieve on the actual source rows.
Primes dividing the affine coefficient are omitted from the sieve product;
the source unit condition makes their root count zero. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.TypeIIDefects
open GoldbachChowla.PublicSupplement.Fractional
open ArithmeticFunction BoundingSieve

def oneRootPrimes (A R : ℕ) : Finset ℕ :=
  (primorial R).primeFactors.filter (fun ell => ¬ ell ∣ A)

def oneRootProduct (A R : ℕ) : ℕ := ∏ ell ∈ oneRootPrimes A R, ell

theorem oneRootProduct_dvd_primorial (A R : ℕ) : oneRootProduct A R ∣ primorial R := by
  apply dvd_trans (Finset.prod_dvd_prod_of_subset (oneRootPrimes A R)
    (primorial R).primeFactors (fun ell => ell) (Finset.filter_subset _ _))
  exact Nat.prod_primeFactors_dvd _

theorem oneRootProduct_squarefree (A R : ℕ) : Squarefree (oneRootProduct A R) :=
  (squarefree_primorial R).squarefree_of_dvd (oneRootProduct_dvd_primorial A R)

theorem oneRootProduct_coprime (A R : ℕ) : (oneRootProduct A R).Coprime A := by
  apply Nat.coprime_prod_left_iff.mpr
  intro ell hell
  obtain ⟨hellP, hellA⟩ := Finset.mem_filter.mp hell
  exact (Nat.prime_of_mem_primeFactors hellP).coprime_iff_not_dvd.mpr hellA

theorem oneRoot_dvd_coprime (A R q : ℕ) (hq : q ∣ oneRootProduct A R) : q.Coprime A :=
  (oneRootProduct_coprime A R).of_dvd_left hq

def oneRootDensity : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun ell => (1 : ℝ)/(ell : ℝ))

theorem oneRootDensity_prime (ell : ℕ) (hell : ell.Prime) :
    oneRootDensity ell = (1 : ℝ)/(ell : ℝ) := by
  simp [oneRootDensity, ArithmeticFunction.prodPrimeFactors_apply hell.ne_zero,
    hell.primeFactors]

theorem oneRootDensity_squarefree (q : ℕ) (hq : Squarefree q) :
    oneRootDensity q = (1 : ℝ)/(q : ℝ) := by
  rw [oneRootDensity, ArithmeticFunction.prodPrimeFactors_apply hq.ne_zero,
    Finset.prod_div_distrib]
  simp only [Finset.prod_const_one]
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hq]

def oneRootSieve (A R : ℕ) : BoundingSieve where
  support := ∅
  prodPrimes := oneRootProduct A R
  prodPrimes_squarefree := oneRootProduct_squarefree A R
  weights := fun _ => 0
  weights_nonneg := fun _ => le_rfl
  totalMass := 0
  nu := oneRootDensity
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := by
    intro ell hell hd
    rw [oneRootDensity_prime ell hell]
    exact div_pos (by norm_num) (by exact_mod_cast hell.pos)
  nu_lt_one_of_prime := by
    intro ell hell hd
    rw [oneRootDensity_prime ell hell]
    exact (div_lt_one (by exact_mod_cast hell.pos)).mpr (by exact_mod_cast hell.one_lt)

def oneRootFiniteDenominator (A R : ℕ) : ℝ := finiteDenominator (oneRootSieve A R) R

theorem oneRootFiniteDenominator_pos (A R : ℕ) (hR : 1 ≤ R) :
    0 < oneRootFiniteDenominator A R := finiteDenominator_pos _ _ hR

theorem oneRootSieve_local_weight (A R ell : ℕ) (hell : ell.Prime) :
    (1-(oneRootSieve A R).nu ell)⁻¹ ≤ 3 := by
  change (1-oneRootDensity ell)⁻¹ ≤ 3
  rw [oneRootDensity_prime ell hell]
  have he : (2 : ℝ) ≤ ell := by exact_mod_cast hell.two_le
  have hp : (0 : ℝ) < ell := by positivity
  have hden : 0 < 1-(1 : ℝ)/(ell : ℝ) := by
    exact sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
  rw [inv_eq_one_div]
  apply (div_le_iff₀ hden).mpr
  field_simp
  nlinarith

theorem natural_interval_zmod_residue_error (a b q : ℕ) [NeZero q]
    (r : ZMod q) (hab : a ≤ b) :
    |(((Finset.Ico a b).filter (fun v : ℕ => (v : ZMod q) = r)).card : ℝ) -
      ((b : ℝ)-a)/(q : ℝ)| ≤ 1 := by
  have h := integer_interval_residue_error (a : ℤ) (b : ℤ) (r.val : ℤ) q
    (by exact_mod_cast hab) (Nat.pos_of_ne_zero (NeZero.ne q))
  have hc := Nat.Ico_filter_modEq_cast a b (r := q) (v := r.val)
  have hcard := congrArg Finset.card hc
  simp only [Finset.card_map] at hcard
  have hf : (Finset.Ico a b).filter (fun v : ℕ => (v : ZMod q) = r) =
      (Finset.Ico a b).filter (fun v : ℕ => v ≡ r.val [MOD q]) := by
    ext v
    simp only [Finset.mem_filter]
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  rw [hf, hcard]
  simpa only [Int.cast_natCast] using h

def oneRootAffineValue (N A v : ℕ) : ℕ := Int.natAbs ((N : ℤ)-(A : ℤ)*v)

theorem oneRootAffineValue_dvd_iff (N A v q : ℕ) :
    q ∣ oneRootAffineValue N A v ↔ (N : ZMod q)-(A : ZMod q)*v = 0 := by
  rw [oneRootAffineValue, ← Int.natCast_dvd_natCast, Int.natCast_natAbs]
  rw [dvd_abs, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp

theorem oneRootAffineValue_residue (N A v q : ℕ) (hA : q.Coprime A) :
    q ∣ oneRootAffineValue N A v ↔ (v : ZMod q) = (A : ZMod q)⁻¹ * N := by
  rw [oneRootAffineValue_dvd_iff]
  have hu : IsUnit (A : ZMod q) := (ZMod.isUnit_iff_coprime A q).mpr hA.symm
  have hmul : (A : ZMod q)⁻¹ * (A : ZMod q) = 1 := by
    rw [mul_comm]
    exact ZMod.mul_inv_of_unit _ hu
  constructor
  · intro h
    have hh : (A : ZMod q)*v = N := (sub_eq_zero.mp h).symm
    calc
      (v : ZMod q) = ((A : ZMod q)⁻¹ * A) * v := by rw [hmul, one_mul]
      _ = _ := by rw [mul_assoc, hh]
  · intro h
    rw [h]
    have hh : (A : ZMod q)*(A : ZMod q)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu
    rw [← mul_assoc, hh, one_mul, sub_self]

theorem oneRoot_affine_interval_error (N A a b q : ℕ) (hab : a ≤ b)
    (hq : Squarefree q) (hA : q.Coprime A) :
    |(((Finset.Ico a b).filter (fun v => q ∣ oneRootAffineValue N A v)).card : ℝ) -
      ((b : ℝ)-a)/(q : ℝ)| ≤ 1 := by
  letI : NeZero q := ⟨hq.ne_zero⟩
  simp_rw [oneRootAffineValue_residue N A _ q hA]
  exact natural_interval_zmod_residue_error a b q _ hab

def oneRootIntervalSieve (N A R a b : ℕ) : BoundingSieve :=
  indexedSieve (oneRootSieve A R) (Finset.Ico a b) (oneRootAffineValue N A)
    (fun _ => 1) (fun _ => by norm_num) ((b : ℝ)-a)

theorem oneRootIntervalSieve_rem (N A R a b q : ℕ) (hab : a ≤ b)
    (hq : q ∣ oneRootProduct A R) :
    |(oneRootIntervalSieve N A R a b).rem q| ≤ 1 := by
  have hsf := (oneRootProduct_squarefree A R).squarefree_of_dvd hq
  have h := oneRoot_affine_interval_error N A a b q hab hsf (oneRoot_dvd_coprime A R q hq)
  unfold BoundingSieve.rem oneRootIntervalSieve
  rw [indexed_multSum]
  change |(∑ v ∈ Finset.Ico a b, if q ∣ oneRootAffineValue N A v then (1 : ℝ) else 0) -
    oneRootDensity q*((b : ℝ)-a)| ≤ _
  rw [oneRootDensity_squarefree q hsf, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  simpa only [one_div, inv_mul_eq_div] using h

theorem oneRoot_interval_sieve_upper (N A R a b : ℕ) (hab : a ≤ b) (hR : 1 ≤ R) :
    (((Finset.Ico a b).filter (fun v =>
      (oneRootProduct A R).Coprime (oneRootAffineValue N A v))).card : ℝ) ≤
      ((b : ℝ)-a)/oneRootFiniteDenominator A R +
        (R : ℝ)^2*(1+Real.log R)^10 := by
  let s := oneRootIntervalSieve N A R a b
  have hlocal : ∀ ell, ell.Prime → ell ∣ s.prodPrimes → (1-s.nu ell)⁻¹ ≤ 3 := by
    intro ell hell hd
    exact oneRootSieve_local_weight A R ell hell
  have he := selberg_error_le_sixPower s (minimizingWeight s R) R
    (minimizingWeight_zero_above s R)
    (minimizingWeight_abs_le_three_pow s R hR hlocal) (by
      intro d hd e he
      have hq : d.lcm e ∣ oneRootProduct A R := Nat.lcm_dvd_iff.mpr
        ⟨Nat.dvd_of_mem_divisors hd, Nat.dvd_of_mem_divisors he⟩
      exact (oneRootIntervalSieve_rem N A R a b (d.lcm e) hab hq).trans
        (one_le_pow₀ (by norm_num)))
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
  have hbound := hmain.trans (add_le_add le_rfl (he.trans hsq))
  have hsift := indexed_siftedSum (oneRootSieve A R) (Finset.Ico a b)
      (oneRootAffineValue N A) (fun _ => (1 : ℝ)) (fun _ => by norm_num) ((b : ℝ)-a)
  change s.siftedSum = _ at hsift
  rw [hsift, ← Finset.sum_filter] at hbound
  change (∑ _v ∈ (Finset.Ico a b).filter (fun v =>
      (oneRootProduct A R).Coprime (oneRootAffineValue N A v)), (1 : ℝ)) ≤
    ((b : ℝ)-a)/oneRootFiniteDenominator A R +
      (R : ℝ)^2*(1+Real.log R)^10 at hbound
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hbound

theorem oneRootAffineValue_eq_sub (N A v : ℕ) (h : A*v ≤ N) :
    oneRootAffineValue N A v = N-A*v := by
  rw [oneRootAffineValue, ← Nat.cast_mul, ← Nat.cast_sub h, Int.natAbs_natCast]

theorem actualSource_nonzero_unit_coefficient (s : Shell) (N A v : ℕ)
    (hF : actualSource s N (N-A*v) ≠ 0) : A.Coprime N := by
  have hcop := (actualSource_support s N (N-A*v) hF).2.1
  have hn := actualSource_nonzero_gt_one s N (N-A*v) hF
  have hle : A*v ≤ N := by omega
  exact ((Nat.coprime_self_sub_left hle).mp hcop).of_dvd_left (dvd_mul_right A v)

theorem oneRoot_zero_root_at_coefficient_prime (N A v ell : ℕ)
    (hell : ell.Prime) (hunit : A.Coprime N) (hA : ell ∣ A) :
    ¬ ell ∣ oneRootAffineValue N A v := by
  intro h
  have hN : ¬ ell ∣ N := hell.coprime_iff_not_dvd.mp (hunit.of_dvd_left hA)
  have hzA : (A : ZMod ell) = 0 := (ZMod.natCast_eq_zero_iff A ell).mpr hA
  have hz := (oneRootAffineValue_dvd_iff N A v ell).mp h
  rw [hzA, zero_mul, sub_zero] at hz
  exact hN ((ZMod.natCast_eq_zero_iff N ell).mp hz)

def actualSourceRow (s : Shell) (N A a b : ℕ) : Finset ℕ :=
  (Finset.Ico a b).filter (fun v => actualSource s N (N-A*v) ≠ 0)

theorem actualSourceRow_empty_of_not_unit (s : Shell) (N A a b : ℕ)
    (hunit : ¬ A.Coprime N) : actualSourceRow s N A a b = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  exact hunit (actualSource_nonzero_unit_coefficient s N A v (Finset.mem_filter.mp hv).2)

theorem actualSource_nonzero_oneRoot_sifted (s : Shell) (N A R v : ℕ)
    (hcut : (R : ℝ)^16 ≤ s.left*N)
    (hF : actualSource s N (N-A*v) ≠ 0) :
    (oneRootProduct A R).Coprime (oneRootAffineValue N A v) := by
  have hn := actualSource_nonzero_gt_one s N (N-A*v) hF
  have hle : A*v ≤ N := by omega
  rw [oneRootAffineValue_eq_sub N A v hle]
  apply Nat.coprime_prod_left_iff.mpr
  intro ell hell
  have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hell).1
  apply hprime.coprime_iff_not_dvd.mpr
  intro hd
  have hrough := actualSource_nonzero_rough s N (N-A*v) hF ell hprime hd
  have hellR : ell ≤ R := hprime.dvd_primorial_iff.mp
    (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hell).1)
  have hpow : ell^16 ≤ R^16 := Nat.pow_le_pow_left hellR 16
  have hshell := (actualSource_support s N (N-A*v) hF).1.1
  have hnR : (R : ℝ)^16 < (N-A*v : ℕ) := hcut.trans_lt hshell
  have hnR' : R^16 < N-A*v := by exact_mod_cast hnR
  omega

/-- The actual, unmodified source row, with its Selberg denominator and
literal proved interval error. There is no support-cardinality premise. -/
theorem actualSourceRow_card_le (s : Shell) (N A R a b : ℕ)
    (hab : a ≤ b) (hR : 1 ≤ R) (hcut : (R : ℝ)^16 ≤ s.left*N) :
    ((actualSourceRow s N A a b).card : ℝ) ≤
      ((b : ℝ)-a)/oneRootFiniteDenominator A R +
        (R : ℝ)^2*(1+Real.log R)^10 := by
  have hsub : actualSourceRow s N A a b ⊆ (Finset.Ico a b).filter (fun v =>
      (oneRootProduct A R).Coprime (oneRootAffineValue N A v)) := by
    intro v hv
    obtain ⟨hv, hF⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hv, actualSource_nonzero_oneRoot_sifted s N A R v hcut hF⟩
  have hc : ((actualSourceRow s N A a b).card : ℝ) ≤
      ((Finset.Ico a b).filter (fun v =>
      (oneRootProduct A R).Coprime (oneRootAffineValue N A v))).card := by
    exact_mod_cast Finset.card_le_card hsub
  exact hc.trans (oneRoot_interval_sieve_upper N A R a b hab hR)

theorem actualSourceRow_dyadic_card_le (s : Shell) (N A R H : ℕ)
    (hR : 1 ≤ R) (hcut : (R : ℝ)^16 ≤ s.left*N) :
    ((actualSourceRow s N A H (2*H)).card : ℝ) ≤
      (H : ℝ)/oneRootFiniteDenominator A R + (R : ℝ)^2*(1+Real.log R)^10 := by
  have h := actualSourceRow_card_le s N A R H (2*H) (by omega) hR hcut
  norm_num only [Nat.cast_mul, Nat.cast_ofNat] at h
  convert h using 1 <;> ring

#print axioms oneRoot_affine_interval_error
#print axioms oneRoot_interval_sieve_upper
#print axioms actualSourceRow_card_le

end GoldbachChowla.TypeIIDefects
