import GoldbachChowla.Analytic.GYKernelEulerConstant
import GoldbachChowla.Analytic.SingularSeriesPositive
import GoldbachChowla.Analytic.PrimeHarmonicBoxes
import GoldbachChowla.Analytic.PrimeLogHarmonicBoxes
import GoldbachChowla.Analytic.DirichletPartialConvolution
import GoldbachChowla.Analytic.GYKernelPrimePowers
import GoldbachChowla.Analytic.DivisorSecondMoment
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Tactic

/-!
Actual arithmetic foundations for the two-root Selberg denominator.

This module defines the literal squarefree denominator, proves its
positivity and exact local Euler correction, and identifies the product
of the correction constants with the inverse Goldbach singular series.
It does not yet claim the uniform summatory asymptotic for that
denominator. In particular no version of that missing estimate is
introduced as an axiom, a sorry, or an equivalent premise.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.PublicSupplement.Fractional

def twoRootCount (N p : ℕ) : ℕ := if p ∣ N then 1 else 2

theorem twoRootCount_pos (N p : ℕ) : 0 < twoRootCount N p := by
  unfold twoRootCount
  split_ifs <;> norm_num

theorem twoRootCount_le_two (N p : ℕ) : twoRootCount N p ≤ 2 := by
  unfold twoRootCount
  split_ifs <;> norm_num

theorem twoRootCount_lt_prime {N p : ℕ} (hN : Even N) (hp : p.Prime) :
    twoRootCount N p < p := by
  by_cases hd : p ∣ N
  · simpa [twoRootCount, hd] using hp.one_lt
  · have hp2 : p ≠ 2 := fun he => hd (he ▸ hN.two_dvd)
    have hgt : 2 < p := by have hh := hp.two_le; omega
    simpa [twoRootCount, hd] using hgt

def twoRootSelbergLocal (N p : ℕ) : ℝ :=
  (twoRootCount N p : ℝ) / ((p : ℝ) - (twoRootCount N p : ℝ))

theorem twoRootSelbergLocal_pos {N p : ℕ} (hN : Even N) (hp : p.Prime) :
    0 < twoRootSelbergLocal N p := by
  apply div_pos
  · exact_mod_cast twoRootCount_pos N p
  · exact sub_pos.mpr (by exact_mod_cast twoRootCount_lt_prime hN hp)

theorem twoRootSelbergLocal_of_dvd {N p : ℕ} (hd : p ∣ N) :
    twoRootSelbergLocal N p = 1 / ((p : ℝ) - 1) := by
  simp [twoRootSelbergLocal, twoRootCount, hd]

theorem twoRootSelbergLocal_of_not_dvd {N p : ℕ} (hd : ¬p ∣ N) :
    twoRootSelbergLocal N p = 2 / ((p : ℝ) - 2) := by
  simp [twoRootSelbergLocal, twoRootCount, hd]

def twoRootSelbergTerm (N d : ℕ) : ℝ :=
  if Squarefree d then ∏ p ∈ d.primeFactors, twoRootSelbergLocal N p else 0

theorem twoRootSelbergTerm_nonneg {N d : ℕ} (hN : Even N) :
    0 ≤ twoRootSelbergTerm N d := by
  unfold twoRootSelbergTerm
  split_ifs
  · exact Finset.prod_nonneg fun p hp =>
      (twoRootSelbergLocal_pos hN (Nat.prime_of_mem_primeFactors hp)).le
  · exact le_rfl

@[simp] theorem twoRootSelbergTerm_one (N : ℕ) : twoRootSelbergTerm N 1 = 1 := by
  simp [twoRootSelbergTerm]

def twoRootSelbergDenominator (N R : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 R, twoRootSelbergTerm N d

theorem twoRootSelbergDenominator_nonneg {N R : ℕ} (hN : Even N) :
    0 ≤ twoRootSelbergDenominator N R := by
  exact Finset.sum_nonneg fun d hd => twoRootSelbergTerm_nonneg hN

theorem twoRootSelbergDenominator_mono {N R S : ℕ} (hN : Even N) (hRS : R ≤ S) :
    twoRootSelbergDenominator N R ≤ twoRootSelbergDenominator N S := by
  unfold twoRootSelbergDenominator
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.Icc_subset_Icc le_rfl hRS
  · intro d hd hnot
    exact twoRootSelbergTerm_nonneg hN

@[simp] theorem twoRootSelbergDenominator_one (N : ℕ) :
    twoRootSelbergDenominator N 1 = 1 := by
  simp [twoRootSelbergDenominator]

theorem one_le_twoRootSelbergDenominator {N R : ℕ} (hN : Even N) (hR : 1 ≤ R) :
    1 ≤ twoRootSelbergDenominator N R := by
  simpa using (twoRootSelbergDenominator_mono hN hR :
    twoRootSelbergDenominator N 1 ≤ twoRootSelbergDenominator N R)

def twoRootEulerC1 (N p : ℕ) : ℝ := twoRootSelbergLocal N p - 2 / (p : ℝ)
def twoRootEulerC2 (N p : ℕ) : ℝ :=
  1 / (p : ℝ)^2 - 2 * twoRootSelbergLocal N p / (p : ℝ)
def twoRootEulerC3 (N p : ℕ) : ℝ := twoRootSelbergLocal N p / (p : ℝ)^2

theorem twoRootEuler_local_polynomial (N p : ℕ) (x : ℝ) :
    (1 + twoRootSelbergLocal N p * x) * (1 - x / (p : ℝ))^2 =
      1 + twoRootEulerC1 N p * x + twoRootEulerC2 N p * x^2 +
        twoRootEulerC3 N p * x^3 := by
  unfold twoRootEulerC1 twoRootEulerC2 twoRootEulerC3
  ring

theorem twoRootEuler_coefficients_of_dvd {N p : ℕ} (hd : p ∣ N)
    (hp : p.Prime) :
    twoRootEulerC1 N p = (2 - (p : ℝ)) / ((p : ℝ) * ((p : ℝ)-1)) ∧
    twoRootEulerC2 N p = -((p : ℝ)+1) / ((p : ℝ)^2 * ((p : ℝ)-1)) ∧
    twoRootEulerC3 N p = 1 / ((p : ℝ)^2 * ((p : ℝ)-1)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℝ)-1 ≠ 0 := by
    have hh : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  simp only [twoRootEulerC1, twoRootEulerC2, twoRootEulerC3,
    twoRootSelbergLocal_of_dvd hd]
  constructor
  · field_simp
    <;> ring
  constructor
  · field_simp
    <;> ring
  · field_simp

theorem twoRootEuler_coefficients_of_not_dvd {N p : ℕ} (hN : Even N)
    (hd : ¬p ∣ N) (hp : p.Prime) :
    twoRootEulerC1 N p = 4 / ((p : ℝ) * ((p : ℝ)-2)) ∧
    twoRootEulerC2 N p = -(3*(p : ℝ)+2) / ((p : ℝ)^2 * ((p : ℝ)-2)) ∧
    twoRootEulerC3 N p = 2 / ((p : ℝ)^2 * ((p : ℝ)-2)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp2 : p ≠ 2 := fun he => hd (he ▸ hN.two_dvd)
  have hgt : (2 : ℝ) < p := by
    have hh : 2 < p := by have hx := hp.two_le; omega
    exact_mod_cast hh
  have hpm2 : (p : ℝ)-2 ≠ 0 := by linarith
  simp only [twoRootEulerC1, twoRootEulerC2, twoRootEulerC3,
    twoRootSelbergLocal_of_not_dvd hd]
  constructor
  · field_simp
    <;> ring
  constructor
  · field_simp
    <;> ring
  · field_simp

def twoRootEulerConstant (N p : ℕ) : ℝ :=
  (1 + twoRootSelbergLocal N p) * (1 - 1 / (p : ℝ))^2

theorem twoRootEulerConstant_eq_wheel_inverse {N p : ℕ} (hN : Even N)
    (hp : p.Prime) : twoRootEulerConstant N p = (wheelPrimeFactor N p)⁻¹ := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℝ)-1 ≠ 0 := by
    have hh : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  by_cases hd : p ∣ N
  · rw [twoRootEulerConstant, twoRootSelbergLocal_of_dvd hd]
    simp only [wheelPrimeFactor, hd, ite_true]
    field_simp
    <;> ring
  · have hp2 : p ≠ 2 := fun he => hd (he ▸ hN.two_dvd)
    have hgt : (2 : ℝ) < p := by
      have hh : 2 < p := by have hx := hp.two_le; omega
      exact_mod_cast hh
    have hpm2 : (p : ℝ)-2 ≠ 0 := by linarith
    rw [twoRootEulerConstant, twoRootSelbergLocal_of_not_dvd hd]
    simp only [wheelPrimeFactor, hd, ite_false]
    have hw : 1 - 1 / ((p : ℝ)-1)^2 =
        (p : ℝ)*((p : ℝ)-2)/((p : ℝ)-1)^2 := by
      field_simp
      ring
    rw [hw, inv_div]
    field_simp [hp0, hp1, hpm2]
    <;> ring

theorem twoRootEulerConstant_hasProd (N : ℕ) (hN0 : N ≠ 0) (hN : Even N) :
    HasProd (fun p : Nat.Primes => twoRootEulerConstant N p.val)
      (singularSeries N)⁻¹ := by
  have h := (wheelPrimeFactor_hasProd_singularSeries N hN0 hN).inv₀
    (singularSeries_pos N).ne'
  apply HasProd.congr_fun h
  intro p
  exact twoRootEulerConstant_eq_wheel_inverse hN p.property

/-! Literal global Dirichlet coefficients, rather than an abstract
summable-kernel hypothesis. -/

def twoRootSelbergAF (N : ℕ) : ArithmeticFunction ℝ :=
  ⟨twoRootSelbergTerm N, by simp [twoRootSelbergTerm]⟩

@[simp] theorem twoRootSelbergAF_apply (N d : ℕ) :
    twoRootSelbergAF N d = twoRootSelbergTerm N d := rfl

theorem twoRootSelbergAF_eq_moebiusSquare (N : ℕ) :
    twoRootSelbergAF N =
      ((ArithmeticFunction.moebius : ArithmeticFunction ℝ).ppow 2).pmul
        (ArithmeticFunction.prodPrimeFactors (twoRootSelbergLocal N)) := by
  ext d
  by_cases hd0 : d = 0
  · subst d
    simp
  rw [ArithmeticFunction.pmul_apply,
    ArithmeticFunction.ppow_apply (by norm_num : 0 < 2),
    ArithmeticFunction.prodPrimeFactors_apply hd0]
  have hm : ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) d)^2 =
      if Squarefree d then 1 else 0 := by
    rw [ArithmeticFunction.intCoe_apply, ← Int.cast_pow, ArithmeticFunction.moebius_sq]
    split_ifs <;> norm_num
  rw [hm]
  by_cases hsq : Squarefree d <;> simp [twoRootSelbergTerm, hsq]

theorem twoRootSelbergAF_isMultiplicative (N : ℕ) :
    (twoRootSelbergAF N).IsMultiplicative := by
  rw [twoRootSelbergAF_eq_moebiusSquare]
  exact (ArithmeticFunction.isMultiplicative_moebius.intCast.ppow (k := 2)).pmul
    (ArithmeticFunction.IsMultiplicative.prodPrimeFactors (twoRootSelbergLocal N))

def twoRootCorrectionAF (N : ℕ) : ArithmeticFunction ℝ :=
  twoRootSelbergAF N *
    dirichletDivideNat (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
    dirichletDivideNat (ArithmeticFunction.moebius : ArithmeticFunction ℝ)

def reciprocalTauAF : ArithmeticFunction ℝ :=
  dirichletDivideNat (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
    dirichletDivideNat (ArithmeticFunction.zeta : ArithmeticFunction ℝ)

theorem twoRootCorrectionAF_isMultiplicative (N : ℕ) :
    (twoRootCorrectionAF N).IsMultiplicative := by
  unfold twoRootCorrectionAF
  exact ((twoRootSelbergAF_isMultiplicative N).mul
    (dirichletDivideNat_isMultiplicative ArithmeticFunction.isMultiplicative_moebius.intCast)).mul
      (dirichletDivideNat_isMultiplicative ArithmeticFunction.isMultiplicative_moebius.intCast)

theorem twoRootCorrection_convolution (N : ℕ) :
    twoRootCorrectionAF N * reciprocalTauAF = twoRootSelbergAF N := by
  unfold twoRootCorrectionAF reciprocalTauAF
  calc
    _ = twoRootSelbergAF N *
        (dirichletDivideNat (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          dirichletDivideNat (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) *
        (dirichletDivideNat (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          dirichletDivideNat (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) := by ring
    _ = _ := by rw [moebiusDivNat_mul_reciprocalNat]; ring

theorem reciprocalTauAF_apply (n : ℕ) :
    reciprocalTauAF n = divisorCountAF n / (n : ℝ) := by
  rw [reciprocalTauAF, ← dirichletDivideNat_mul, dirichletDivideNat_apply]
  congr 1
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  change (∑ d ∈ n.divisors, (ArithmeticFunction.zeta : ArithmeticFunction ℝ) d) =
    divisorCountAF n
  rw [divisorCountAF_eq_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  simp [ArithmeticFunction.zeta_apply_ne hd0]

theorem twoRootSelbergDenominator_convolution (N R : ℕ) (hR : 0 < R) :
    twoRootSelbergDenominator N R =
      ∑ d ∈ Finset.Icc 1 R, twoRootCorrectionAF N d *
        ∑ m ∈ Finset.Icc 1 ⌊(R : ℝ)/(d : ℝ)⌋₊, reciprocalTauAF m := by
  have hh := dirichlet_partial_convolution (twoRootCorrectionAF N) reciprocalTauAF
    (fun _ => (1 : ℝ)) (x := (R : ℝ)) (by exact_mod_cast hR)
  simpa only [twoRootCorrection_convolution, twoRootSelbergAF_apply, mul_one,
    Nat.floor_natCast, twoRootSelbergDenominator] using hh

end GoldbachChowla.PublicSupplement.Fractional
