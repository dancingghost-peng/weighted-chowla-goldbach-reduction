import Mathlib.Tactic

/-! Finite incidence obstruction for one-sided prime deletion and nonnegative
composite compensation. The moduli include 1 and a disjoint prime family. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla.RestrictedParity

def mass (s : Finset ℕ) (f : ℕ → ℝ) : ℝ := ∑ n ∈ s, f n

def zeroClass (s : Finset ℕ) (f : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ n ∈ s, if q ∣ n then f n else 0

def fullError (s mods : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ q ∈ mods, |zeroClass s f q|

theorem zeroClass_sub (s : Finset ℕ) (a b : ℕ → ℝ) (q : ℕ) :
    zeroClass s (fun n => b n - a n) q = zeroClass s b q - zeroClass s a q := by
  simp only [zeroClass, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  split_ifs <;> ring

theorem zeroClass_one (s : Finset ℕ) (f : ℕ → ℝ) : zeroClass s f 1 = mass s f := by
  simp [zeroClass, mass]

theorem incidence_sum (s primes : Finset ℕ) (b : ℕ → ℝ) :
    (∑ q ∈ primes, zeroClass s b q) =
      ∑ n ∈ s, ((primes.filter (fun q => q ∣ n)).card : ℝ) * b n := by
  unfold zeroClass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  rw [← Finset.sum_filter]
  simp

theorem twice_mass_le_prime_error (s primes : Finset ℕ) (a b : ℕ → ℝ)
    (_ha : ∀ n ∈ s, 0 ≤ a n) (hb : ∀ n ∈ s, 0 ≤ b n)
    (hdelete : ∀ q ∈ primes, ∀ n ∈ s, q ∣ n → a n = 0)
    (htwo : ∀ n ∈ s, b n ≠ 0 → 2 ≤ (primes.filter (fun q => q ∣ n)).card) :
    2 * mass s b ≤ fullError s primes (fun n => b n - a n) := by
  have hz (q : ℕ) (hq : q ∈ primes) : zeroClass s a q = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    split_ifs with hd
    · exact hdelete q hq n hn hd
    · rfl
  have hn (q : ℕ) : 0 ≤ zeroClass s b q := by
    apply Finset.sum_nonneg
    intro n hn
    split_ifs <;> simp_all
  have hid : fullError s primes (fun n => b n - a n) =
      ∑ q ∈ primes, zeroClass s b q := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [zeroClass_sub, hz q hq, sub_zero, abs_of_nonneg (hn q)]
  rw [hid, incidence_sum, mass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  by_cases hbn : b n = 0
  · simp [hbn]
  · apply mul_le_mul_of_nonneg_right _ (hb n hn)
    exact_mod_cast htwo n hn hbn

/-- Including modulus 1 controls the total variation of this one-sided change. -/
theorem one_sided_error_lower (s mods primes : Finset ℕ) (a b : ℕ → ℝ)
    (hone : 1 ∈ mods) (hsub : primes ⊆ mods) (hnot : 1 ∉ primes)
    (ha : ∀ n ∈ s, 0 ≤ a n) (hb : ∀ n ∈ s, 0 ≤ b n)
    (hdelete : ∀ q ∈ primes, ∀ n ∈ s, q ∣ n → a n = 0)
    (htwo : ∀ n ∈ s, b n ≠ 0 → 2 ≤ (primes.filter (fun q => q ∣ n)).card) :
    2 * mass s b + |mass s b - mass s a| ≤
      fullError s mods (fun n => b n - a n) := by
  have hp := twice_mass_le_prime_error s primes a b ha hb hdelete htwo
  have hu : insert 1 primes ⊆ mods := Finset.insert_subset hone hsub
  have hs : fullError s (insert 1 primes) (fun n => b n - a n) ≤
      fullError s mods (fun n => b n - a n) := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => abs_nonneg _)
  have hm : mass s (fun n => b n - a n) = mass s b - mass s a := by
    simp [mass, Finset.sum_sub_distrib]
  rw [fullError, Finset.sum_insert hnot, zeroClass_one, hm] at hs
  unfold fullError at hp
  linarith

theorem mass_sum_le_error (s mods primes : Finset ℕ) (a b : ℕ → ℝ)
    (hone : 1 ∈ mods) (hsub : primes ⊆ mods) (hnot : 1 ∉ primes)
    (ha : ∀ n ∈ s, 0 ≤ a n) (hb : ∀ n ∈ s, 0 ≤ b n)
    (hdelete : ∀ q ∈ primes, ∀ n ∈ s, q ∣ n → a n = 0)
    (htwo : ∀ n ∈ s, b n ≠ 0 → 2 ≤ (primes.filter (fun q => q ∣ n)).card) :
    mass s a + mass s b ≤ fullError s mods (fun n => b n - a n) := by
  have h := one_sided_error_lower s mods primes a b hone hsub hnot ha hb hdelete htwo
  have hh := neg_le_abs (mass s b - mass s a)
  linarith

theorem variation_eq_mass_sum (s : Finset ℕ) (a b : ℕ → ℝ)
    (ha : ∀ n ∈ s, 0 ≤ a n) (hb : ∀ n ∈ s, 0 ≤ b n)
    (hdisj : ∀ n ∈ s, a n = 0 ∨ b n = 0) :
    (∑ n ∈ s, |b n - a n|) = mass s a + mass s b := by
  rw [mass, mass, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  rcases hdisj n hn with hz | hz
  · simp [hz, abs_of_nonneg (hb n hn)]
  · simp [hz, abs_of_nonneg (ha n hn)]

theorem weighted_change_le (s : Finset ℕ) (δ w : ℕ → ℝ) (M : ℝ)
    (hw : ∀ n ∈ s, |w n| ≤ M) :
    |∑ n ∈ s, w n * δ n| ≤ M * ∑ n ∈ s, |δ n| := by
  calc
    _ ≤ ∑ n ∈ s, |w n * δ n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ s, M * |δ n| := by
      apply Finset.sum_le_sum
      intro n hn
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hw n hn) (abs_nonneg _)
    _ = _ := (Finset.mul_sum _ _ _).symm

end GoldbachChowla.RestrictedParity
