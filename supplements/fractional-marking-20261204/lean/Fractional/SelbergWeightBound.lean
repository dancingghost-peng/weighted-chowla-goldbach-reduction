import Fractional.SelbergOptimal

/-! Absolute bounds on the very same weights that attain the finite
Selberg minimum.  The proof uses a quotient-divisor injection, not an
assumed asymptotic or a bound on a different candidate family. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.PublicSupplement.Fractional

open Finset Nat ArithmeticFunction BoundingSieve

def upperSelbergDivisors (s : BoundingSieve) (R d : ℕ) : Finset ℕ :=
  (levelDivisors s R).filter (fun r => d ∣ r)

theorem quotient_selberg_sum_le (s : BoundingSieve) (R d : ℕ) :
    (∑ r ∈ upperSelbergDivisors s R d, s.selbergTerms (r / d)) ≤
      finiteDenominator s R := by
  let A := upperSelbergDivisors s R d
  have hinj : Set.InjOn (fun r : ℕ => r / d) (A : Set ℕ) := by
    intro r hr t ht heq
    change r / d = t / d at heq
    have hdr := (Finset.mem_filter.mp hr).2
    have hdt := (Finset.mem_filter.mp ht).2
    have hrr := Nat.div_mul_cancel hdr
    have htt := Nat.div_mul_cancel hdt
    rw [heq] at hrr
    exact hrr.symm.trans htt
  have himage : A.image (fun r => r / d) ⊆ levelDivisors s R := by
    intro k hk
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
    have hrlevel := (Finset.mem_filter.mp hr).1
    have hdr := (Finset.mem_filter.mp hr).2
    have hrP := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hrlevel).1
    have hqP : r / d ∣ s.prodPrimes := (Nat.div_dvd_of_dvd hdr).trans hrP
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨hqP, BoundingSieve.prodPrimes_ne_zero (s := s)⟩,
      (Nat.div_le_self r d).trans (Finset.mem_filter.mp hrlevel).2⟩
  calc
    _ = ∑ k ∈ A.image (fun r => r / d), s.selbergTerms k :=
      (Finset.sum_image hinj).symm
    _ ≤ ∑ k ∈ levelDivisors s R, s.selbergTerms k := by
      apply Finset.sum_le_sum_of_subset_of_nonneg himage
      intro k hk hnot
      exact (BoundingSieve.selbergTerms_pos (s := s)
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk).1)).le
    _ = _ := rfl

theorem selbergTerms_factor_of_dvd (s : BoundingSieve) (r d : ℕ)
    (hrP : r ∣ s.prodPrimes) (hdr : d ∣ r) :
    s.selbergTerms r = s.selbergTerms d * s.selbergTerms (r / d) := by
  have hsf := BoundingSieve.squarefree_of_dvd_prodPrimes (s := s) hrP
  have hsprod : Squarefree (d * (r / d)) := by
    rw [Nat.mul_div_cancel' hdr]
    exact hsf
  have hcop := Nat.coprime_of_squarefree_mul hsprod
  have hm := (BoundingSieve.selbergTerms_isMultiplicative (s := s)).map_mul_of_coprime hcop
  simpa only [Nat.mul_div_cancel' hdr] using hm

theorem minimizingWeight_expanded (s : BoundingSieve) (R d : ℕ)
    (hdP : d ∣ s.prodPrimes) :
    minimizingWeight s R d = (s.nu d)⁻¹ *
      ∑ r ∈ upperSelbergDivisors s R d,
        muR (r / d) * (muR r * s.selbergTerms r / finiteDenominator s R) := by
  unfold minimizingWeight inverseSelbergWeight
  rw [ite_eq_left hdP]
  congr 1
  unfold upperSelbergDivisors levelDivisors
  simp_rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hd : d ∣ r <;> by_cases hle : r ≤ R <;>
    simp [minimizingDiagonal, levelDivisors, hr, hd, hle]

theorem minimizingWeight_abs_le_prime_product (s : BoundingSieve) (R d : ℕ)
    (hR : 1 ≤ R) (hdP : d ∣ s.prodPrimes) :
    |minimizingWeight s R d| ≤ ∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹ := by
  have hG := finiteDenominator_pos s R hR
  have hnu := BoundingSieve.nu_pos_of_dvd_prodPrimes (s := s) hdP
  have hSd := BoundingSieve.selbergTerms_pos (s := s) hdP
  have hmu : ∀ r : ℕ, |muR r| ≤ 1 := by
    intro r
    unfold muR
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)
  have hsum : (∑ r ∈ upperSelbergDivisors s R d,
        s.selbergTerms r / finiteDenominator s R) ≤ s.selbergTerms d := by
    have heq : (∑ r ∈ upperSelbergDivisors s R d, s.selbergTerms r) =
        s.selbergTerms d *
          ∑ r ∈ upperSelbergDivisors s R d, s.selbergTerms (r / d) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have hrlevel := (Finset.mem_filter.mp hr).1
      exact selbergTerms_factor_of_dvd s r d
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hrlevel).1)
        (Finset.mem_filter.mp hr).2
    rw [← Finset.sum_div, heq]
    have hratio : (∑ r ∈ upperSelbergDivisors s R d,
        s.selbergTerms (r / d)) / finiteDenominator s R ≤ 1 := by
      apply (div_le_iff₀ hG).mpr
      simpa using quotient_selberg_sum_le s R d
    calc
      _ = s.selbergTerms d *
          ((∑ r ∈ upperSelbergDivisors s R d, s.selbergTerms (r / d)) /
            finiteDenominator s R) := by ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hratio hSd.le
  calc
    _ = (s.nu d)⁻¹ *
        |∑ r ∈ upperSelbergDivisors s R d,
          muR (r / d) * (muR r * s.selbergTerms r / finiteDenominator s R)| := by
      rw [minimizingWeight_expanded s R d hdP, abs_mul,
        abs_of_pos (inv_pos.mpr hnu)]
    _ ≤ (s.nu d)⁻¹ *
        ∑ r ∈ upperSelbergDivisors s R d, s.selbergTerms r / finiteDenominator s R := by
      apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hnu).le
      calc
        _ ≤ ∑ r ∈ upperSelbergDivisors s R d,
            |muR (r / d) * (muR r * s.selbergTerms r / finiteDenominator s R)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro r hr
          have hrP := Nat.dvd_of_mem_divisors
            (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
          have hSr := BoundingSieve.selbergTerms_pos (s := s) hrP
          have hprod : |muR (r / d) * muR r| ≤ 1 := by
            rw [abs_mul]
            simpa using mul_le_mul (hmu (r / d)) (hmu r) (abs_nonneg (muR r))
              (by norm_num : (0 : ℝ) ≤ 1)
          have hratio0 := div_nonneg hSr.le hG.le
          have heq : muR (r / d) *
              (muR r * s.selbergTerms r / finiteDenominator s R) =
                (muR (r / d) * muR r) *
                  (s.selbergTerms r / finiteDenominator s R) := by ring
          rw [heq, abs_mul, abs_of_nonneg hratio0]
          simpa using mul_le_mul_of_nonneg_right hprod hratio0
    _ ≤ (s.nu d)⁻¹ * s.selbergTerms d :=
      mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hnu).le
    _ = _ := by
      rw [BoundingSieve.selbergTerms_apply]
      rw [← mul_assoc, inv_mul_cancel₀ hnu.ne', one_mul]

/-- The coefficient bound for the actual attaining minimizer. -/
theorem minimizingWeight_abs_le_three_pow (s : BoundingSieve) (R : ℕ)
    (hR : 1 ≤ R)
    (hlocal : ∀ p : ℕ, p.Prime → p ∣ s.prodPrimes → (1 - s.nu p)⁻¹ ≤ 3)
    (d : ℕ) :
    |minimizingWeight s R d| ≤ (3 : ℝ) ^ d.primeFactors.card := by
  by_cases hdP : d ∣ s.prodPrimes
  · calc
      _ ≤ ∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹ :=
        minimizingWeight_abs_le_prime_product s R d hR hdP
      _ ≤ ∏ _p ∈ d.primeFactors, (3 : ℝ) := by
        apply Finset.prod_le_prod₀
        · intro p hp
          exact (inv_pos.mpr (sub_pos.mpr (s.nu_lt_one_of_prime p
            (Nat.prime_of_mem_primeFactors hp) ((Nat.dvd_of_mem_primeFactors hp).trans hdP)))).le
        · intro p hp
          exact hlocal p (Nat.prime_of_mem_primeFactors hp)
            ((Nat.dvd_of_mem_primeFactors hp).trans hdP)
      _ = _ := by simp
  · simp [minimizingWeight, inverseSelbergWeight, hdP]

theorem finite_selberg_optimal_weights (s : BoundingSieve) (R : ℕ)
    (hR : 1 ≤ R)
    (hlocal : ∀ p : ℕ, p.Prime → p ∣ s.prodPrimes → (1 - s.nu p)⁻¹ ≤ 3) :
    ∃ w : ℕ → ℝ, w 1 = 1 ∧ (∀ d, R < d → w d = 0) ∧
      s.mainSum (BoundingSieve.lambdaSquared w) = 1 / finiteDenominator s R ∧
      (∀ d, |w d| ≤ (3 : ℝ) ^ d.primeFactors.card) := by
  exact ⟨minimizingWeight s R, minimizingWeight_one s R hR,
    fun d hd => minimizingWeight_zero_above s R d hd,
    minimizingWeight_main s R hR,
    fun d => minimizingWeight_abs_le_three_pow s R hR hlocal d⟩

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.minimizingWeight_abs_le_three_pow
#print axioms GoldbachChowla.PublicSupplement.Fractional.finite_selberg_optimal_weights
