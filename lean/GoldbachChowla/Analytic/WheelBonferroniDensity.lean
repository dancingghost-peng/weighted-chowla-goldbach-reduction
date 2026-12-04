import GoldbachChowla.Analytic.WheelBonferroni
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Finite weighted Bonferroni inequalities for an Euler product with local
parameters in `[0,1]`. These are polynomial inequalities over actual finsets. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

def weightedElementary {α : Type*} (s : Finset α) (u : α → ℝ) (r : ℕ) : ℝ :=
  ∑ t ∈ s.powersetCard r, ∏ p ∈ t, u p

def weightedBonferroni {α : Type*} (s : Finset α) (u : α → ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * weightedElementary s u j

theorem weightedElementary_zero {α : Type*} (s : Finset α) (u : α → ℝ) :
    weightedElementary s u 0 = 1 := by
  simp [weightedElementary, Finset.powersetCard_zero]

theorem weightedElementary_empty {α : Type*} (u : α → ℝ) (r : ℕ) :
    weightedElementary ∅ u r = if r = 0 then 1 else 0 := by
  cases r with
  | zero => simp [weightedElementary_zero]
  | succ r =>
    have h : (∅ : Finset α).powersetCard (r + 1) = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simp)
    simp [weightedElementary, h]

theorem weightedElementary_nonneg {α : Type*} (s : Finset α) (u : α → ℝ)
    (r : ℕ) (hu : ∀ p ∈ s, 0 ≤ u p) : 0 ≤ weightedElementary s u r := by
  apply Finset.sum_nonneg
  intro t ht
  apply Finset.prod_nonneg
  intro p hp
  exact hu p ((Finset.mem_powersetCard.mp ht).1 hp)

theorem weightedElementary_insert {α : Type*} [DecidableEq α]
    (s : Finset α) (u : α → ℝ) (a : α) (ha : a ∉ s) (r : ℕ) :
    weightedElementary (insert a s) u (r + 1) =
      weightedElementary s u (r + 1) + u a * weightedElementary s u r := by
  have hdisj : Disjoint (s.powersetCard (r + 1)) ((s.powersetCard r).image (insert a)) := by
    apply Finset.disjoint_left.mpr
    intro t ht himg
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp himg
    exact ha ((Finset.mem_powersetCard.mp ht).1 (Finset.mem_insert_self a v))
  have hinj : Set.InjOn (insert a) (↑(s.powersetCard r) : Set (Finset α)) := by
    intro t ht v hv heq
    have hta : a ∉ t := fun h => ha ((Finset.mem_powersetCard.mp ht).1 h)
    have hva : a ∉ v := fun h => ha ((Finset.mem_powersetCard.mp hv).1 h)
    simpa only [Finset.erase_insert hta, Finset.erase_insert hva] using
      congrArg (fun z : Finset α => z.erase a) heq
  simp only [weightedElementary, Finset.powersetCard_succ_insert ha,
    Finset.sum_union hdisj, Finset.sum_image hinj, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  have hta : a ∉ t := fun h => ha ((Finset.mem_powersetCard.mp ht).1 h)
  exact Finset.prod_insert hta

theorem weightedBonferroni_zero {α : Type*} (s : Finset α) (u : α → ℝ) :
    weightedBonferroni s u 0 = 1 := by
  simp [weightedBonferroni, weightedElementary_zero]

theorem weightedBonferroni_empty {α : Type*} (u : α → ℝ) (r : ℕ) :
    weightedBonferroni ∅ u r = 1 := by
  simp [weightedBonferroni, weightedElementary_empty]

theorem weightedBonferroni_succ {α : Type*} (s : Finset α) (u : α → ℝ) (r : ℕ) :
    weightedBonferroni s u (r + 1) = weightedBonferroni s u r +
      (-1 : ℝ) ^ (r + 1) * weightedElementary s u (r + 1) := by
  exact Finset.sum_range_succ _ _

theorem weightedBonferroni_insert {α : Type*} [DecidableEq α]
    (s : Finset α) (u : α → ℝ) (a : α) (ha : a ∉ s) (r : ℕ) :
    weightedBonferroni (insert a s) u r =
      (1-u a) * weightedBonferroni s u r +
        u a * (-1 : ℝ)^r * weightedElementary s u r := by
  induction r with
  | zero => simp [weightedBonferroni_zero, weightedElementary_zero]
  | succ r ih =>
    rw [weightedBonferroni_succ, ih, weightedElementary_insert s u a ha r,
      weightedBonferroni_succ, pow_succ]
    ring

theorem weightedBonferroni_even_upper {α : Type*} (s : Finset α) (u : α → ℝ)
    (r : ℕ) (hr : Even r) (hu : ∀ p ∈ s, 0 ≤ u p ∧ u p ≤ 1) :
    (∏ p ∈ s, (1-u p)) ≤ weightedBonferroni s u r := by
  classical
  revert hu
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp [weightedBonferroni_empty]
  | @insert a s ha ih =>
    intro hu
    have hua := hu a (Finset.mem_insert_self a s)
    have hus : ∀ p ∈ s, 0 ≤ u p ∧ u p ≤ 1 :=
      fun p hp => hu p (Finset.mem_insert_of_mem hp)
    have hi := ih hus
    have he := weightedElementary_nonneg s u r (fun p hp => (hus p hp).1)
    rw [weightedBonferroni_insert s u a ha r, Finset.prod_insert ha, hr.neg_one_pow]
    have h₁ := mul_nonneg (sub_nonneg.mpr hua.2) (sub_nonneg.mpr hi)
    have h₂ := mul_nonneg hua.1 he
    nlinarith

theorem weightedBonferroni_odd_lower {α : Type*} (s : Finset α) (u : α → ℝ)
    (r : ℕ) (hr : Odd r) (hu : ∀ p ∈ s, 0 ≤ u p ∧ u p ≤ 1) :
    weightedBonferroni s u r ≤ (∏ p ∈ s, (1-u p)) := by
  classical
  revert hu
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp [weightedBonferroni_empty]
  | @insert a s ha ih =>
    intro hu
    have hua := hu a (Finset.mem_insert_self a s)
    have hus : ∀ p ∈ s, 0 ≤ u p ∧ u p ≤ 1 :=
      fun p hp => hu p (Finset.mem_insert_of_mem hp)
    have hi := ih hus
    have he := weightedElementary_nonneg s u r (fun p hp => (hus p hp).1)
    rw [weightedBonferroni_insert s u a ha r, Finset.prod_insert ha, hr.neg_one_pow]
    have h₁ := mul_nonneg (sub_nonneg.mpr hua.2) (sub_nonneg.mpr hi)
    have h₂ := mul_nonneg hua.1 he
    nlinarith

theorem weightedBonferroni_adjacent {α : Type*} (s : Finset α) (u : α → ℝ)
    (r : ℕ) (hr : Even r) (hu : ∀ p ∈ s, 0 ≤ u p ∧ u p ≤ 1) :
    weightedBonferroni s u (r + 1) ≤ (∏ p ∈ s, (1-u p)) ∧
      (∏ p ∈ s, (1-u p)) ≤ weightedBonferroni s u r :=
  ⟨weightedBonferroni_odd_lower s u (r+1) hr.add_one hu,
    weightedBonferroni_even_upper s u r hr hu⟩

/-- The absolute remainder is bounded by the first omitted elementary
symmetric sum. -/
theorem weightedBonferroni_error_le_elementary {α : Type*}
    (s : Finset α) (u : α → ℝ) (r : ℕ)
    (hu : ∀ p ∈ s, 0 ≤ u p ∧ u p ≤ 1) :
    |weightedBonferroni s u r - (∏ p ∈ s, (1-u p))| ≤
      weightedElementary s u (r + 1) := by
  rcases Nat.even_or_odd r with hr | hr
  · have hup := weightedBonferroni_even_upper s u r hr hu
    have hlo := weightedBonferroni_odd_lower s u (r+1) hr.add_one hu
    rw [abs_of_nonneg (sub_nonneg.mpr hup)]
    rw [weightedBonferroni_succ, pow_succ, hr.neg_one_pow] at hlo
    linarith
  · have hlo := weightedBonferroni_odd_lower s u r hr hu
    have hup := weightedBonferroni_even_upper s u (r+1) hr.add_one hu
    rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
    rw [weightedBonferroni_succ, pow_succ, hr.neg_one_pow] at hup
    linarith

end GoldbachChowla
