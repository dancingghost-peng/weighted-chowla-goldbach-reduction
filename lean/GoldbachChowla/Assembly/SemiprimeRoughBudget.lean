import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Nat.Squarefree
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic

open Filter
open scoped BigOperators

namespace GoldbachChowla.SemiprimeRoughBudget

/-- At a cutoff whose fourth power exceeds the target, a rough partner
has between one and three prime factors, counted with multiplicity. -/
theorem rough_rank_bounds {m z : ℕ} (hm : 1 < m) (hz : 0 < z)
    (hsize : m < z ^ 4) (hrough : ∀ p ∈ m.primeFactorsList, z ≤ p) :
    1 ≤ m.primeFactorsList.length ∧ m.primeFactorsList.length ≤ 3 := by
  have hne := (Nat.primeFactorsList_ne_nil m).2 hm
  have hprod := List.pow_length_le_prod m.primeFactorsList z hrough
  rw [Nat.prod_primeFactorsList (by omega : m ≠ 0)] at hprod
  refine ⟨List.length_pos_iff.mpr hne, ?_⟩
  by_contra! hlarge
  exact (not_le_of_gt hsize) ((Nat.pow_le_pow_right hz (by omega)).trans hprod)

/-- In the squarefree rank-two layer, both factors are primes and they are distinct. -/
theorem rank_two_factors {m z : ℕ} (hsq : Squarefree m)
    (hrough : ∀ p ∈ m.primeFactorsList, z ≤ p)
    (hrank : m.primeFactorsList.length = 2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z ≤ p ∧ z ≤ q ∧ p < q ∧ m = p * q := by
  obtain ⟨p, q, hlist⟩ := List.length_eq_two.mp hrank
  have hp : p ∈ m.primeFactorsList := by simp [hlist]
  have hq : q ∈ m.primeFactorsList := by simp [hlist]
  have hne : p ≠ q := by simpa [hlist] using hsq.nodup_primeFactorsList
  have hle : p ≤ q := by simpa [hlist] using (Nat.primeFactorsList_sorted m).pairwise
  have hprod := Nat.prod_primeFactorsList hsq.ne_zero
  rw [hlist] at hprod
  refine ⟨p, q, Nat.prime_of_mem_primeFactorsList hp, Nat.prime_of_mem_primeFactorsList hq,
    hrough p hp, hrough q hq, lt_of_le_of_ne hle hne, ?_⟩
  simpa using hprod.symm

/-- Weighted mass of an exact prime-factor layer on the reflected partner side. -/
noncomputable def layerMass (sources : Finset ℕ) (N : ℕ) (w : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ n ∈ sources.filter (fun n => (N - n).primeFactorsList.length = j), w n

/-- Split the already squarefree rough support into the three possible layers. -/
theorem layerMass_partition (sources : Finset ℕ) (N z : ℕ) (w : ℕ → ℝ)
    (hz : 0 < z)
    (hsupport : ∀ n ∈ sources, 1 < N - n ∧ N - n < z ^ 4 ∧
      ∀ p ∈ (N - n).primeFactorsList, z ≤ p) :
    (∑ n ∈ sources, w n) =
      layerMass sources N w 1 + layerMass sources N w 2 + layerMass sources N w 3 := by
  simp only [layerMass, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨h1, hsize, hrough⟩ := hsupport n hn
  obtain ⟨hl, hu⟩ := rough_rank_bounds h1 hz hsize hrough
  let j := (N - n).primeFactorsList.length
  change w n = ((if j = 1 then w n else 0) + (if j = 2 then w n else 0)) +
    (if j = 3 then w n else 0)
  have hj : j = 1 ∨ j = 2 ∨ j = 3 := by dsimp [j]; omega
  rcases hj with hj | hj | hj <;> simp [hj]

/-- A pointwise logarithmic weight bound converts the rank-two mass to a count. -/
theorem layerMass_le_weight_bound (sources : Finset ℕ) (N : ℕ) (w : ℕ → ℝ) (C : ℝ)
    (hw : ∀ n ∈ sources, w n ≤ C) :
    layerMass sources N w 2 ≤
      C * (sources.filter (fun n => (N - n).primeFactorsList.length = 2)).card := by
  calc
    layerMass sources N w 2 ≤
        ∑ _n ∈ sources.filter (fun n => (N - n).primeFactorsList.length = 2), C :=
      Finset.sum_le_sum (fun n hn => hw n (Finset.mem_filter.mp hn).1)
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

/-- The signed difference matters because the second layer occurs twice. -/
theorem second_layer_budget {total first second third lower signed upper : ℝ}
    (hsplit : total = first + second + third) (htotal : lower ≤ total)
    (hsigned : first - second ≤ signed) (hupper : third ≤ upper) :
    lower - signed - upper ≤ 2 * second := by
  linarith

/-- Assemble normalized asymptotic inputs while retaining each analytic estimate
as a hypothesis. The filter can, for example, be restricted to even targets. -/
theorem eventually_second_layer_lower {α : Type*} {l : Filter α}
    (unit total first second third : α → ℝ) (g b u target : ℝ)
    (hmargin : 2 * target < g - b - u)
    (hunit : ∀ᶠ x in l, 0 < unit x)
    (hsplit : ∀ᶠ x in l, total x = first x + second x + third x)
    (htotal : ∀ ε > 0, ∀ᶠ x in l, (g - ε) * unit x ≤ total x)
    (hsigned : ∀ ε > 0, ∀ᶠ x in l, first x - second x ≤ (b + ε) * unit x)
    (hthird : ∀ ε > 0, ∀ᶠ x in l, third x ≤ (u + ε) * unit x) :
    ∀ᶠ x in l, target * unit x ≤ second x := by
  let ε := (g - b - u - 2 * target) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hcoeff : 2 * target ≤ (g - ε) - (b + ε) - (u + ε) := by
    dsimp [ε]
    linarith
  filter_upwards [hunit, hsplit, htotal ε hε, hsigned ε hε, hthird ε hε]
    with x hx hxs hxt hxd hx3
  have hbudget := second_layer_budget hxs hxt hxd hx3
  have hscaled := mul_le_mul_of_nonneg_right hcoeff hx.le
  simp only [sub_mul, mul_assoc] at hscaled
  linarith

end GoldbachChowla.SemiprimeRoughBudget

