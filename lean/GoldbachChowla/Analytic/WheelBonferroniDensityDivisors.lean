import GoldbachChowla.Analytic.WheelBonferroniDensityActual
import GoldbachChowla.Analytic.WheelBonferroniModuli
import Mathlib.Data.Nat.GCD.BigOperators

/-! The weighted polynomial is precisely the actual truncated Möbius/totient
divisor density, with the original target coprimality mask retained. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

theorem weightedBonferroni_eq_subset {α : Type*} (s : Finset α)
    (u : α → ℝ) (r : ℕ) :
    weightedBonferroni s u r = ∑ t ∈ s.powerset,
      if t.card ≤ r then (-1 : ℝ)^t.card*(∏ p ∈ t, u p) else 0 := by
  classical
  let T := s.powerset.filter (fun t => t.card ≤ r)
  have hmap : ∀ t ∈ T, t.card ∈ Finset.range (r+1) := by
    intro t ht
    exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp ht).2; omega)
  calc
    _ = ∑ j ∈ Finset.range (r+1),
        ∑ t ∈ T.filter (fun t => t.card = j), (-1 : ℝ)^t.card*(∏ p ∈ t, u p) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjr : j ≤ r := by have := Finset.mem_range.mp hj; omega
      have hset : T.filter (fun t => t.card = j) = s.powersetCard j := by
        ext t
        simp only [T, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨ht, _⟩, heq⟩
          exact ⟨ht, heq⟩
        · rintro ⟨ht, heq⟩
          exact ⟨⟨ht, by omega⟩, heq⟩
      rw [hset, weightedElementary, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      rw [(Finset.mem_powersetCard.mp ht).2]
    _ = ∑ t ∈ T, (-1 : ℝ)^t.card*(∏ p ∈ t, u p) :=
      Finset.sum_fiberwise_of_maps_to hmap _
    _ = _ := Finset.sum_filter _ _

theorem totient_cast_eq_primeFactors_product {d : ℕ} (hd : Squarefree d) :
    (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ)-1) := by
  have htot : d.totient = ∏ p ∈ d.primeFactors, (p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hd,
      Nat.div_self hd.ne_zero.bot_lt, one_mul]
  rw [htot, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]

theorem moebius_div_totient_eq_primeFactors_product {d : ℕ} (hd : Squarefree d) :
    muR d/(d.totient : ℝ) = (-1 : ℝ)^d.primeFactors.card *
      ∏ p ∈ d.primeFactors, wheelDensityParameter p := by
  unfold muR wheelDensityParameter
  rw [moebius_eq_neg_one_pow_primeFactors_card hd, totient_cast_eq_primeFactors_product hd]
  push_cast
  simp only [div_eq_mul_inv, one_mul, Finset.prod_inv_distrib]

def wheelTruncatedDivisorDensity (a N r : ℕ) : ℝ :=
  ∑ d ∈ (wheelModulus a N).divisors.filter (fun d => d.Coprime N),
    if ArithmeticFunction.cardDistinctFactors d ≤ r then muR d/(d.totient : ℝ) else 0

theorem wheelTruncatedDivisorDensity_eq_weighted (a N r : ℕ) :
    wheelTruncatedDivisorDensity a N r =
      weightedBonferroni (wheelDensityPrimes a N) wheelDensityParameter r := by
  classical
  rw [weightedBonferroni_eq_subset]
  unfold wheelTruncatedDivisorDensity
  apply Finset.sum_bij (fun d _ => d.primeFactors)
  · intro d hd
    obtain ⟨hdw, hdn⟩ := Finset.mem_filter.mp hd
    have hsub := wheel_divisor_primeFactors_subset a N d (Nat.dvd_of_mem_divisors hdw)
    apply Finset.mem_powerset.mpr
    intro p hp
    exact Finset.mem_filter.mpr ⟨hsub hp,
      (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
        (hdn.of_dvd_left (Nat.dvd_of_mem_primeFactors hp))⟩
  · intro d hd e he hde
    have hds := wheel_divisor_squarefree a N d
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)
    have hes := wheel_divisor_squarefree a N e
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1)
    calc
      d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hds).symm
      _ = ∏ p ∈ e.primeFactors, p := by rw [hde]
      _ = e := Nat.prod_primeFactors_of_squarefree hes
  · intro t ht
    have hsub := Finset.mem_powerset.mp ht
    have hpw : ∀ p ∈ t, p ∈ wheelPrimes a N :=
      fun p hp => (Finset.mem_filter.mp (hsub hp)).1
    have hprime : ∀ p ∈ t, p.Prime :=
      fun p hp => prime_of_mem_wheelPrimes a N p (hpw p hp)
    let d := ∏ p ∈ t, p
    have hdw : d ∣ wheelModulus a N :=
      Finset.prod_dvd_prod_of_subset t (wheelPrimes a N) id (fun p hp => hpw p hp)
    have hdn : d.Coprime N := by
      apply Nat.coprime_prod_left_iff.mpr
      intro p hp
      exact (hprime p hp).coprime_iff_not_dvd.mpr (Finset.mem_filter.mp (hsub hp)).2
    exact ⟨d, Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hdw, (wheelModulus_pos a N).ne'⟩, hdn⟩,
      Nat.primeFactors_prod hprime⟩
  · intro d hd
    rw [cardDistinctFactors_eq_primeFactors_card,
      moebius_div_totient_eq_primeFactors_product
        (wheel_divisor_squarefree a N d
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1))]

theorem wheelDensityTruncation_eq_divisorDensity (a N r : ℕ) :
    wheelDensityTruncation a N r = wheelMultiplier a N *
      wheelTruncatedDivisorDensity a N r := by
  rw [wheelTruncatedDivisorDensity_eq_weighted]
  rfl

theorem wheelTruncatedDivisorDensity_eq_moduli (a N r : ℕ) :
    wheelTruncatedDivisorDensity a N r =
      ∑ d ∈ (wheelModulus a N).divisors,
        if d.Coprime N ∧ ArithmeticFunction.cardDistinctFactors d ≤ r then
          muR d/(d.totient : ℝ) else 0 := by
  classical
  rw [wheelTruncatedDivisorDensity, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hc : d.Coprime N <;>
    by_cases hr : ArithmeticFunction.cardDistinctFactors d ≤ r <;> simp [hc, hr]

end GoldbachChowla
