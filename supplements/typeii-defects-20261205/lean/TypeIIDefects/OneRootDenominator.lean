import TypeIIDefects.OneRootSieve
import TypeIIDefects.OneRootHarmonic
import Fractional.SelbergWeightBound
import Mathlib.Data.Nat.Totient
import GoldbachChowla.Analytic.TotientSummatory

/-! The literal one-root Selberg denominator and its coefficient loss.
The excluded primes are exactly those dividing the affine coefficient. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open scoped ArithmeticFunction.Moebius

namespace GoldbachChowla.TypeIIDefects
open GoldbachChowla.PublicSupplement.Fractional
open ArithmeticFunction BoundingSieve

theorem oneRoot_totient_real_product (d : ℕ) :
    (Nat.totient d : ℝ) =
      (d : ℝ) * ∏ ell ∈ d.primeFactors, (1 - (ell : ℝ)⁻¹) := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors d)
  push_cast at h
  exact h

theorem oneRoot_selbergTerms_eq_totient (A R d : ℕ) (hd : Squarefree d) :
    (oneRootSieve A R).selbergTerms d = 1 / (Nat.totient d : ℝ) := by
  rw [BoundingSieve.selbergTerms_apply]
  change oneRootDensity d * (∏ ell ∈ d.primeFactors,
    (1 - oneRootDensity ell)⁻¹) = _
  rw [oneRootDensity_squarefree d hd]
  have hp : (∏ ell ∈ d.primeFactors, (1 - oneRootDensity ell)⁻¹) =
      ∏ ell ∈ d.primeFactors, (1 - (ell : ℝ)⁻¹)⁻¹ := by
    apply Finset.prod_congr rfl
    intro ell hell
    rw [oneRootDensity_prime ell (Nat.prime_of_mem_primeFactors hell), one_div]
  rw [hp]
  rw [oneRoot_totient_real_product]
  simp only [one_div, mul_inv, Finset.prod_inv_distrib]

theorem oneRootProduct_one (R : ℕ) : oneRootProduct 1 R = primorial R := by
  have hf : oneRootPrimes 1 R = (primorial R).primeFactors := by
    apply Finset.filter_eq_self.mpr
    intro ell hell
    exact (Nat.prime_of_mem_primeFactors hell).not_dvd_one
  rw [oneRootProduct, hf, Nat.prod_primeFactors_of_squarefree (squarefree_primorial R)]

theorem oneRoot_levelDivisors_eq (A R : ℕ) :
    levelDivisors (oneRootSieve A R) R =
      (Finset.Icc 1 R).filter (fun d => Squarefree d ∧ d.Coprime A) := by
  ext d
  constructor
  · intro hd
    obtain ⟨hd, hdR⟩ := Finset.mem_filter.mp hd
    have hdP : d ∣ oneRootProduct A R := Nat.dvd_of_mem_divisors hd
    have hds := (oneRootProduct_squarefree A R).squarefree_of_dvd hdP
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hds.ne_zero, hdR⟩,
        hds, oneRoot_dvd_coprime A R d hdP⟩
  · intro hd
    obtain ⟨hdI, hds, hdc⟩ := Finset.mem_filter.mp hd
    have hdR := (Finset.mem_Icc.mp hdI).2
    have hsub : d.primeFactors ⊆ oneRootPrimes A R := by
      intro ell hell
      have hellp := Nat.prime_of_mem_primeFactors hell
      have helld := Nat.dvd_of_mem_primeFactors hell
      apply Finset.mem_filter.mpr
      constructor
      · rw [primeFactors_primorial]
        exact (mem_paperPrimesLE R ell).mpr ⟨hellp, (Nat.le_of_dvd
          (Nat.pos_of_ne_zero hds.ne_zero) helld).trans hdR⟩
      · exact hellp.coprime_iff_not_dvd.mp (hdc.of_dvd_left helld)
    have hdP : d ∣ oneRootProduct A R := by
      rw [← Nat.prod_primeFactors_of_squarefree hds]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨hdP, (oneRootProduct_squarefree A R).ne_zero⟩, hdR⟩

theorem oneRootFiniteDenominator_eq (A R : ℕ) :
    oneRootFiniteDenominator A R =
      ∑ d ∈ (Finset.Icc 1 R).filter (fun d => Squarefree d ∧ d.Coprime A),
        1 / (Nat.totient d : ℝ) := by
  unfold oneRootFiniteDenominator finiteDenominator
  rw [oneRoot_levelDivisors_eq]
  apply Finset.sum_congr rfl
  intro d hd
  exact oneRoot_selbergTerms_eq_totient A R d (Finset.mem_filter.mp hd).2.1

theorem oneRootFiniteDenominator_one_eq (R : ℕ) :
    oneRootFiniteDenominator 1 R =
      ∑ d ∈ (Finset.Icc 1 R).filter (fun d => Squarefree d),
        1 / (Nat.totient d : ℝ) := by
  rw [oneRootFiniteDenominator_eq]
  simp

theorem oneRoot_totient_ratio_product (A : ℕ) (hA : A ≠ 0) :
    (A : ℝ) / (Nat.totient A : ℝ) =
      ∏ ell ∈ A.primeFactors, (1 - (ell : ℝ)⁻¹)⁻¹ := by
  have hAr : (A : ℝ) ≠ 0 := by exact_mod_cast hA
  rw [oneRoot_totient_real_product, div_mul_eq_div_div, div_self hAr,
    one_div, Finset.prod_inv_distrib]

theorem oneRoot_squarefree_divisor_sum (A : ℕ) :
    (∑ d ∈ A.divisors.filter (fun d => Squarefree d),
      1 / (Nat.totient d : ℝ)) = (A : ℝ) / (Nat.totient A : ℝ) := by
  rw [paper_totient_divisor_identity, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hds : Squarefree d
  · have hmu : (μ d : ℝ)^2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hds
    simp only [ite_eq_left hds, hmu]
  · simp [hds, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hds]

/-- Removing every prime dividing A costs at most the genuine totient ratio.
The proof is a weighted injection through gcd; it contains no asymptotic input. -/
theorem oneRootFiniteDenominator_remove_primes (A R : ℕ) (hA : A ≠ 0) :
    oneRootFiniteDenominator 1 R ≤
      ((A : ℝ) / (Nat.totient A : ℝ)) * oneRootFiniteDenominator A R := by
  rw [oneRootFiniteDenominator_one_eq, oneRootFiniteDenominator_eq]
  let S := (Finset.Icc 1 R).filter (fun d => Squarefree d)
  let U := A.divisors.filter (fun d => Squarefree d)
  let V := (Finset.Icc 1 R).filter (fun d => Squarefree d ∧ d.Coprime A)
  let e : ℕ → ℕ × ℕ := fun n => (n.gcd A, n / n.gcd A)
  have hinj : Set.InjOn e (S : Set ℕ) := by
    intro n hn m hm hnm
    have h1 := congrArg Prod.fst hnm
    have h2 := congrArg Prod.snd hnm
    dsimp [e] at h1 h2
    have hn' := Nat.mul_div_cancel' (Nat.gcd_dvd_left n A)
    have hm' := Nat.mul_div_cancel' (Nat.gcd_dvd_left m A)
    calc
      n = n.gcd A * (n / n.gcd A) := hn'.symm
      _ = m.gcd A * (m / m.gcd A) := congrArg₂ (fun x y : ℕ => x*y) h1 h2
      _ = m := hm'
  have himage : S.image e ⊆ U.product V := by
    intro z hz
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hnI, hns⟩ := Finset.mem_filter.mp hn
    have hgs : Squarefree (n.gcd A) :=
      hns.squarefree_of_dvd (Nat.gcd_dvd_left n A)
    have hqs : Squarefree (n / n.gcd A) :=
      hns.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n A))
    apply Finset.mem_product.mpr
    constructor
    · exact Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n A, hA⟩, hgs⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.pos_of_ne_zero hqs.ne_zero,
          (Nat.div_le_self n _).trans (Finset.mem_Icc.mp hnI).2⟩,
        hqs, Nat.coprime_div_gcd_of_squarefree hns hA⟩
  have hw : ∀ n ∈ S, (1 : ℝ) / (Nat.totient n : ℝ) ≤
      (1 / (Nat.totient (e n).1 : ℝ)) * (1 / (Nat.totient (e n).2 : ℝ)) := by
    intro n hn
    have hns := (Finset.mem_filter.mp hn).2
    have hmul : n.gcd A * (n / n.gcd A) = n :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left n A)
    have hcop : (n.gcd A).Coprime (n / n.gcd A) :=
      Nat.coprime_of_squarefree_mul (hmul.symm ▸ hns)
    have hphi := Nat.totient_mul hcop
    rw [hmul] at hphi
    dsimp [e]
    rw [hphi, Nat.cast_mul]
    exact le_of_eq (by ring)
  have hsum := Finset.sum_le_sum_of_injOn
    (f := fun n : ℕ => (1 : ℝ)/(Nat.totient n : ℝ))
    (g := fun z : ℕ × ℕ => (1 : ℝ)/(Nat.totient z.1 : ℝ)*
      ((1 : ℝ)/(Nat.totient z.2 : ℝ)))
    e hinj himage hw (fun z hz hnot => by positivity)
  change (∑ n ∈ S, (1 : ℝ)/(Nat.totient n : ℝ)) ≤ _
  calc
    _ ≤ ∑ z ∈ U.product V,
        (1/(Nat.totient z.1 : ℝ))*(1/(Nat.totient z.2 : ℝ)) := hsum
    _ = (∑ d ∈ U, 1/(Nat.totient d : ℝ))*
        (∑ d ∈ V, 1/(Nat.totient d : ℝ)) := by
      rw [Finset.product_eq_sprod, Finset.sum_product, Finset.sum_mul_sum]
    _ = _ := by rw [show (∑ d ∈ U, 1/(Nat.totient d : ℝ)) =
      (A : ℝ)/(Nat.totient A : ℝ) from oneRoot_squarefree_divisor_sum A]

theorem oneRootFiniteDenominator_log_le (A R : ℕ) (hA : A ≠ 0) :
    Real.log (R : ℝ) ≤
      2*((A : ℝ)/(Nat.totient A : ℝ))*oneRootFiniteDenominator A R := by
  have hlog := oneRoot_unrestricted_log_le R
  rw [← oneRootFiniteDenominator_one_eq] at hlog
  exact hlog.trans ((mul_le_mul_of_nonneg_left
    (oneRootFiniteDenominator_remove_primes A R hA) (by norm_num)).trans_eq (by ring))

/-- A uniform elementary lower bound with an absolute factor one half. -/
theorem oneRootFiniteDenominator_log_lower (A R : ℕ) (hA : A ≠ 0) :
    ((Nat.totient A : ℝ)/(A : ℝ))*Real.log R/2 ≤
      oneRootFiniteDenominator A R := by
  have hAr : (A : ℝ) ≠ 0 := by exact_mod_cast hA
  have hphi : (Nat.totient A : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_eq_zero.not.mpr hA)
  have h := mul_le_mul_of_nonneg_left (oneRootFiniteDenominator_log_le A R hA)
    (show 0 ≤ (Nat.totient A : ℝ)/(A : ℝ) by positivity)
  have heq : (Nat.totient A : ℝ)/(A : ℝ)*
      (2*((A : ℝ)/(Nat.totient A : ℝ))*oneRootFiniteDenominator A R) =
      2*oneRootFiniteDenominator A R := by
    field_simp [hAr, hphi]
  rw [heq] at h
  linarith

theorem oneRootFiniteDenominator_inv_le (A R : ℕ) (hA : A ≠ 0) (hR : 1 < R) :
    1/oneRootFiniteDenominator A R ≤
      (2*((A : ℝ)/(Nat.totient A : ℝ)))/Real.log R := by
  have hG := oneRootFiniteDenominator_pos A R (by omega)
  have hL : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast hR)
  apply (div_le_div_iff₀ hG hL).mpr
  simpa only [one_mul] using oneRootFiniteDenominator_log_le A R hA

#print axioms oneRootFiniteDenominator_eq
#print axioms oneRootFiniteDenominator_remove_primes
#print axioms oneRootFiniteDenominator_log_lower
#print axioms oneRootFiniteDenominator_inv_le

end GoldbachChowla.TypeIIDefects

