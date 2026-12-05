import TypeIIDefects.HighProductKernel

/-!
Finite support-interior identities for the original Type II entries.
This file proves no analytic correlation saving or global Goldbach budget.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.SupportInterior

open TypeIIDefects

theorem finite_variance_about_reference {ι : Type*} (s : Finset ι)
    (t : ι → ℝ) (L : ℝ) :
    (s.card : ℝ) * (∑ i ∈ s, t i ^ 2) - (∑ i ∈ s, t i) ^ 2 =
      (s.card : ℝ) * (∑ i ∈ s, (t i - L) ^ 2) -
        (∑ i ∈ s, (t i - L)) ^ 2 := by
  have hsum : (∑ i ∈ s, (t i - L)) = (∑ i ∈ s, t i) - (s.card : ℝ) * L := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hterm : ∀ i, (t i - L)^2 = t i^2 - 2*L*t i + L^2 := by
    intro i
    ring
  have hsq : (∑ i ∈ s, (t i - L)^2) =
      (∑ i ∈ s, t i^2) - 2*L*(∑ i ∈ s, t i) + (s.card : ℝ)*L^2 := by
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, hsq]
  ring

theorem finite_variance_le_card_sq_of_reference_bound {ι : Type*}
    (s : Finset ι) (t : ι → ℝ) (L K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ i ∈ s, |t i - L| ≤ K) :
    (s.card : ℝ) * (∑ i ∈ s, t i^2) - (∑ i ∈ s, t i)^2 ≤
      (s.card : ℝ)^2 * K^2 := by
  have hsq : (∑ i ∈ s, (t i-L)^2) ≤ (s.card : ℝ)*K^2 := by
    calc
      _ ≤ ∑ _i ∈ s, K^2 := by
        apply Finset.sum_le_sum
        intro i hi
        have h := (sq_le_sq₀ (abs_nonneg (t i-L)) hK).mpr (hbound i hi)
        simpa only [sq_abs] using h
      _ = _ := by simp
  rw [finite_variance_about_reference s t L]
  have h := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)
  nlinarith [sq_nonneg (∑ i ∈ s, (t i-L))]

def smallMangoldt (V v : ℕ) : ℝ :=
  ∑ e ∈ v.divisors, if e ≤ V then ArithmeticFunction.vonMangoldt e else 0

theorem truncatedMangoldt_add_smallMangoldt (V v : ℕ) :
    truncatedMangoldt V v + smallMangoldt V v = Real.log (v : ℝ) := by
  unfold truncatedMangoldt smallMangoldt
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ e ∈ v.divisors, ArithmeticFunction.vonMangoldt e := by
      apply Finset.sum_congr rfl
      intro e he
      by_cases h : V < e <;> simp [h, Nat.not_le_of_lt, Nat.le_of_not_gt]
    _ = _ := ArithmeticFunction.vonMangoldt_sum

theorem muR_swap_of_odd_product (d v : ℕ) (hodd : muR (d*v) = -1) :
    muR v = -muR d := by
  have hc : d.Coprime v := by
    by_contra hnc
    have hz : muR (d*v) = 0 := by
      simp only [muR, moebius_product, if_neg hnc, Int.cast_zero]
    linarith
  have hprod : muR (d*v) = muR d * muR v := by
    unfold muR
    rw [moebius_product, if_pos hc]
    push_cast
    rfl
  rcases ArithmeticFunction.moebius_eq_or d with hd | hd | hd
  · have hdR : muR d = 0 := by unfold muR; exact_mod_cast hd
    rw [hdR, zero_mul] at hprod
    linarith
  · have hdR : muR d = 1 := by unfold muR; exact_mod_cast hd
    rw [hdR, one_mul] at hprod
    linarith
  · have hdR : muR d = -1 := by unfold muR; exact_mod_cast hd
    rw [hdR] at hprod
    linarith

theorem actual_raw_odd_product_pair (s : Shell) (N p V d v : ℕ)
    (hodd : muR (d*v) = -1) :
    muR d * rawTypeIIEntry s N p V d v +
        muR v * rawTypeIIEntry s N p V v d =
      muR d * ((Real.log (v : ℝ)-Real.log (d : ℝ)) +
        (smallMangoldt V d-smallMangoldt V v)) /
          Real.log ((d*v : ℕ) : ℝ) * actualSource s N (N-p*d*v) := by
  have hv : truncatedMangoldt V v = Real.log (v : ℝ)-smallMangoldt V v := by
    linarith [truncatedMangoldt_add_smallMangoldt V v]
  have hd : truncatedMangoldt V d = Real.log (d : ℝ)-smallMangoldt V d := by
    linarith [truncatedMangoldt_add_smallMangoldt V d]
  have hsource : p*v*d = p*d*v := by ac_rfl
  unfold rawTypeIIEntry
  rw [muR_swap_of_odd_product d v hodd, hsource, Nat.mul_comm v d, hv, hd]
  ring

def actualOddProductSum (s : Shell) (N p V : ℕ) (I : Finset ℕ) : ℝ :=
  ∑ d ∈ I, ∑ v ∈ I,
    if muR (d*v) = -1 then muR d * rawTypeIIEntry s N p V d v else 0

theorem actual_raw_odd_product_swap (s : Shell) (N p V : ℕ) (I : Finset ℕ) :
    2 * actualOddProductSum s N p V I =
      ∑ d ∈ I, ∑ v ∈ I, if muR (d*v) = -1 then
        muR d * ((Real.log (v : ℝ)-Real.log (d : ℝ)) +
          (smallMangoldt V d-smallMangoldt V v)) /
          Real.log ((d*v : ℕ) : ℝ) * actualSource s N (N-p*d*v)
      else 0 := by
  let f : ℕ → ℕ → ℝ := fun d v =>
    if muR (d*v) = -1 then muR d * rawTypeIIEntry s N p V d v else 0
  have hswap : (∑ d ∈ I, ∑ v ∈ I, f v d) = ∑ d ∈ I, ∑ v ∈ I, f d v := by
    exact Finset.sum_comm
  have hpair : 2 * actualOddProductSum s N p V I =
      ∑ d ∈ I, ∑ v ∈ I, (f d v+f v d) := by
    simp only [Finset.sum_add_distrib]
    rw [hswap]
    change 2 * (∑ d ∈ I, ∑ v ∈ I, f d v) = _
    ring
  rw [hpair]
  apply Finset.sum_congr rfl
  intro d hdI
  apply Finset.sum_congr rfl
  intro v hvI
  by_cases hodd : muR (d*v) = -1
  · simp only [f, hodd, if_true, Nat.mul_comm v d]
    exact actual_raw_odd_product_pair s N p V d v hodd
  · simp [f, hodd, Nat.mul_comm v d]

theorem actual_high_odd_product_pair (s : Shell) (N p V R d v : ℕ)
    (hodd : muR (d*v) = -1) :
    muR d * highProductRawTypeIIEntry s N p V R d v +
        muR v * highProductRawTypeIIEntry s N p V R v d =
      muR d * ((Real.log (v : ℝ)-Real.log (d : ℝ)) +
        (smallMangoldt V d-smallMangoldt V v) +
        (lowProductMangoldt V R v d-lowProductMangoldt V R d v)) /
          Real.log ((d*v : ℕ) : ℝ) * actualSource s N (N-p*d*v) := by
  have hv : truncatedMangoldt V v = Real.log (v : ℝ)-smallMangoldt V v := by
    linarith [truncatedMangoldt_add_smallMangoldt V v]
  have hd : truncatedMangoldt V d = Real.log (d : ℝ)-smallMangoldt V d := by
    linarith [truncatedMangoldt_add_smallMangoldt V d]
  have hhv : highProductMangoldt V R d v =
      truncatedMangoldt V v-lowProductMangoldt V R d v := by
    linarith [lowProductMangoldt_add_highProductMangoldt V R d v]
  have hhd : highProductMangoldt V R v d =
      truncatedMangoldt V d-lowProductMangoldt V R v d := by
    linarith [lowProductMangoldt_add_highProductMangoldt V R v d]
  have hsource : p*v*d = p*d*v := by ac_rfl
  unfold highProductRawTypeIIEntry
  rw [muR_swap_of_odd_product d v hodd, hsource, Nat.mul_comm v d, hhv, hhd, hv, hd]
  ring

def actualOddHighProductSum (s : Shell) (N p V R : ℕ) (I : Finset ℕ) : ℝ :=
  ∑ d ∈ I, ∑ v ∈ I,
    if muR (d*v) = -1 then muR d * highProductRawTypeIIEntry s N p V R d v else 0

theorem actual_high_odd_product_swap (s : Shell) (N p V R : ℕ) (I : Finset ℕ) :
    2 * actualOddHighProductSum s N p V R I =
      ∑ d ∈ I, ∑ v ∈ I, if muR (d*v) = -1 then
        muR d * ((Real.log (v : ℝ)-Real.log (d : ℝ)) +
          (smallMangoldt V d-smallMangoldt V v) +
          (lowProductMangoldt V R v d-lowProductMangoldt V R d v)) /
          Real.log ((d*v : ℕ) : ℝ) * actualSource s N (N-p*d*v)
      else 0 := by
  let f : ℕ → ℕ → ℝ := fun d v =>
    if muR (d*v) = -1 then muR d * highProductRawTypeIIEntry s N p V R d v else 0
  have hswap : (∑ d ∈ I, ∑ v ∈ I, f v d) = ∑ d ∈ I, ∑ v ∈ I, f d v := by
    exact Finset.sum_comm
  have hpair : 2 * actualOddHighProductSum s N p V R I =
      ∑ d ∈ I, ∑ v ∈ I, (f d v+f v d) := by
    simp only [Finset.sum_add_distrib]
    rw [hswap]
    change 2 * (∑ d ∈ I, ∑ v ∈ I, f d v) = _
    ring
  rw [hpair]
  apply Finset.sum_congr rfl
  intro d hdI
  apply Finset.sum_congr rfl
  intro v hvI
  by_cases hodd : muR (d*v) = -1
  · simp only [f, hodd, if_true, Nat.mul_comm v d]
    exact actual_high_odd_product_pair s N p V R d v hodd
  · simp [f, hodd, Nat.mul_comm v d]

#print axioms finite_variance_about_reference
#print axioms finite_variance_le_card_sq_of_reference_bound
#print axioms truncatedMangoldt_add_smallMangoldt
#print axioms muR_swap_of_odd_product
#print axioms actual_raw_odd_product_pair
#print axioms actual_raw_odd_product_swap
#print axioms actual_high_odd_product_pair
#print axioms actual_high_odd_product_swap

end GoldbachChowla.SupportInterior
