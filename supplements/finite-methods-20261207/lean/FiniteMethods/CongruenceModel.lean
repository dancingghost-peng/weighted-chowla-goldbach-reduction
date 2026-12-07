import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.ModEq
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
Finite identities for the three-prime partition model. The prime-coordinate
pushforward, its sampling errors and the analytic bounds are paper inputs.
-/

open scoped BigOperators

namespace CongruenceModel

inductive Slot
  | first | second | third
  deriving DecidableEq

inductive Partition
  | singles | join12 | join13 | join23 | joined
  deriving DecidableEq

instance : Fintype Partition where
  elems := {.singles, .join12, .join13, .join23, .joined}
  complete π := by cases π <;> simp

inductive Pin
  | unpinned | single (slot : Slot)
  deriving DecidableEq

def blocks : Partition → List (List Slot)
  | .singles => [[.first], [.second], [.third]]
  | .join12 => [[.first, .second], [.third]]
  | .join13 => [[.first, .third], [.second]]
  | .join23 => [[.second, .third], [.first]]
  | .joined => [[.first, .second, .third]]

def coefficient (π : Partition) : ℤ :=
  ((blocks π).map fun block =>
    (-1 : ℤ) ^ (block.length - 1) * (Nat.factorial (block.length - 1) : ℤ)).prod

def compatible (pin : Pin) (π : Partition) : Bool :=
  match pin with
  | .unpinned => true
  | .single i => (blocks π).contains [i]

def maskedCoefficient (pin : Pin) (π : Partition) : ℤ :=
  if compatible pin π then coefficient π else 0

theorem coefficient_values :
    coefficient .singles = 1 ∧ coefficient .join12 = -1 ∧
    coefficient .join13 = -1 ∧ coefficient .join23 = -1 ∧ coefficient .joined = 2 := by
  decide

theorem sum_maskedCoefficient (pin : Pin) :
    (∑ π : Partition, maskedCoefficient pin π) = 0 := by
  cases pin with
  | unpinned => decide
  | single i => cases i <;> decide

theorem abs_sum_of_marginal (pin : Pin) (center : ℝ)
    (observed error : Partition → ℝ)
    (herror : ∀ π, compatible pin π = true → |observed π - center| ≤ error π) :
    |∑ π : Partition, (maskedCoefficient pin π : ℝ) * observed π| ≤
      ∑ π : Partition, |(maskedCoefficient pin π : ℝ)| * error π := by
  have hcast : ∑ π : Partition, (maskedCoefficient pin π : ℝ) = 0 := by
    exact_mod_cast sum_maskedCoefficient pin
  have hcancel :
      (∑ π : Partition, (maskedCoefficient pin π : ℝ) * (observed π - center)) =
        ∑ π : Partition, (maskedCoefficient pin π : ℝ) * observed π := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hcast, zero_mul, sub_zero]
  rw [← hcancel]
  calc
    _ ≤ ∑ π : Partition, |(maskedCoefficient pin π : ℝ) * (observed π - center)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro π _
      rw [abs_mul]
      cases h : compatible pin π
      · simp [maskedCoefficient, h]
      · exact mul_le_mul_of_nonneg_left (herror π h) (abs_nonneg _)

theorem dvd_mul_iff_reduced_dvd (d t M : ℕ) (hd : 0 < d) :
    d ∣ t * M ↔ d / d.gcd t ∣ M := by
  let g := d.gcd t
  have hg : 0 < g := Nat.gcd_pos_of_pos_left t hd
  have hcoprime : Nat.Coprime (d / g) (t / g) :=
    Nat.coprime_div_gcd_div_gcd hg
  have hd' : g * (d / g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d t)
  have ht' : g * (t / g) = t := Nat.mul_div_cancel' (Nat.gcd_dvd_right d t)
  calc
    d ∣ t * M ↔ g * (d / g) ∣ g * ((t / g) * M) := by rw [← mul_assoc, hd', ht']
    _ ↔ d / g ∣ (t / g) * M := Nat.mul_dvd_mul_iff_left hg
    _ ↔ d / d.gcd t ∣ M := hcoprime.dvd_mul_left

structure Representation where
  integerAxis : ℕ
  primeAxes : List ℕ
  deriving DecidableEq

def Representation.value (r : Representation) : ℕ :=
  r.integerAxis * r.primeAxes.prod

theorem prime_dvd_prime_axes_iff {p : ℕ} (hp : p.Prime) (axes : List ℕ)
    (hprime : ∀ q ∈ axes, Nat.Prime q) :
    p ∣ axes.prod ↔ p ∈ axes := by
  induction axes with
  | nil => simp [hp.not_dvd_one]
  | cons q qs ih =>
    have hq : q.Prime := hprime q (by simp)
    have hd : p ∣ q ↔ p = q := by
      constructor
      · intro h
        exact ((Nat.dvd_prime hq).1 h).resolve_left hp.ne_one
      · rintro rfl
        exact dvd_rfl
    rw [List.prod_cons, hp.dvd_mul, hd, ih (fun a ha => hprime a (by simp [ha]))]
    simp

/-- Below a bound that excludes every pair of prime coordinates, a divisor
of their product is one or a single coordinate. -/
theorem divisor_of_separated_primes (P d : ℕ) (axes : List ℕ)
    (hprime : ∀ q ∈ axes, Nat.Prime q)
    (hsep : axes.Pairwise (fun a b => P < a * b))
    (hsize : d ≤ P) (hd : d ∣ axes.prod) :
    d = 1 ∨ d ∈ axes := by
  induction axes generalizing d with
  | nil =>
    exact Or.inl (Nat.dvd_one.mp (by simpa using hd))
  | cons p ps ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hsep
    have hp : Nat.Prime p := hprime p (by simp)
    have hprimes : ∀ q ∈ ps, Nat.Prime q := fun q hq => hprime q (by simp [hq])
    by_cases hpd : p ∣ d
    · obtain ⟨k, rfl⟩ := hpd
      have hkd : k ∣ ps.prod := (Nat.mul_dvd_mul_iff_left hp.pos).mp (by simpa using hd)
      have hksize : k ≤ P := by
        calc
          k = 1 * k := (one_mul _).symm
          _ ≤ p * k := Nat.mul_le_mul_right k hp.one_lt.le
          _ ≤ P := hsize
      rcases ih k hprimes htail hksize hkd with hk | hk
      · exact Or.inr (by simp [hk])
      · exact False.elim ((not_lt_of_ge hsize) (hhead k hk))
    · have hcoprime : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
      have hdprod : d ∣ ps.prod := hcoprime.dvd_mul_left.mp (by simpa using hd)
      rcases ih d hprimes htail hsize hdprod with hd1 | hdps
      · exact Or.inl hd1
      · exact Or.inr (by simp [hdps])

theorem reduced_modulus_one_or_prime (P d t : ℕ) (axes : List ℕ)
    (hd : 0 < d) (hsize : d ≤ P)
    (hprime : ∀ q ∈ axes, Nat.Prime q)
    (hsep : axes.Pairwise (fun a b => P < a * b))
    (hm : d ∣ t * axes.prod) :
    d / d.gcd t = 1 ∨ d / d.gcd t ∈ axes := by
  exact divisor_of_separated_primes P _ axes hprime hsep
    ((Nat.div_le_self _ _).trans hsize) ((dvd_mul_iff_reduced_dvd d t _ hd).mp hm)

/-- If the tested primes exceed the integer axis, the progression detects
exactly the tested prime coordinates in the representation. -/
theorem window_divisors_eq_filter (mods : Finset ℕ) (r : Representation)
    (hmods : ∀ p ∈ mods, Nat.Prime p ∧ r.integerAxis < p)
    (hpos : 0 < r.integerAxis)
    (hprime : ∀ q ∈ r.primeAxes, Nat.Prime q) :
    mods.filter (fun p => p ∣ r.value) = mods.filter (fun p => p ∈ r.primeAxes) := by
  ext p
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro hp
  obtain ⟨hpp, hlarge⟩ := hmods p hp
  have hnot : ¬ p ∣ r.integerAxis := by
    intro h
    exact (not_le_of_gt hlarge) (Nat.le_of_dvd hpos h)
  rw [Representation.value, hpp.dvd_mul, or_iff_right hnot]
  exact prime_dvd_prime_axes_iff hpp r.primeAxes hprime

noncomputable def supportedWeight (c : ℝ) (reps : Partition → Finset Representation)
    (mass : Partition → Representation → ℝ) (m : ℕ) : ℝ :=
  c * ∑ π : Partition, (coefficient π : ℝ) *
    ∑ r ∈ (reps π).filter (fun r => r.value = m), mass π r

theorem weighted_hit_eq_windowCount (shell mods : Finset ℕ)
    (reps : Partition → Finset Representation) (mass : Partition → Representation → ℝ)
    (c : ℝ) (hshell : ∀ π r, r ∈ reps π → r.value ∈ shell) :
    (∑ p ∈ mods, ∑ m ∈ shell.filter (fun m => p ∣ m), supportedWeight c reps mass m) =
      c * ∑ π : Partition, (coefficient π : ℝ) *
        ∑ r ∈ reps π, (mods.filter (fun p => p ∣ r.value)).card * mass π r := by
  classical
  let term (p m : ℕ) (π : Partition) (r : Representation) :=
    if r.value = m ∧ p ∣ r.value then c * ((coefficient π : ℝ) * mass π r) else 0
  have hread (p m : ℕ) :
      (if p ∣ m then supportedWeight c reps mass m else 0) =
        ∑ π : Partition, ∑ r ∈ reps π, term p m π r := by
    by_cases hp : p ∣ m
    · simp only [supportedWeight, hp, ↓reduceIte, Finset.sum_filter, Finset.mul_sum,
        mul_ite, mul_zero]
      apply Finset.sum_congr rfl
      intro π _
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : r.value = m
      · simp [term, hr, hp]
      · simp [term, hr]
    · simp only [hp, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro π _
      apply Finset.sum_eq_zero
      intro r _
      by_cases hr : r.value = m
      · simp [term, hr, hp]
      · simp [term, hr]
  have hrow (π : Partition) (r : Representation) (hr : r ∈ reps π) (p : ℕ) :
      (∑ m ∈ shell, term p m π r) =
        if p ∣ r.value then c * ((coefficient π : ℝ) * mass π r) else 0 := by
    by_cases hp : p ∣ r.value
    · simp [term, hp, hshell π r hr]
    · simp [term, hp]
  calc
    _ = ∑ p ∈ mods, ∑ m ∈ shell, ∑ π : Partition, ∑ r ∈ reps π, term p m π r := by
      simp only [Finset.sum_filter, hread]
    _ = ∑ p ∈ mods, ∑ π : Partition, ∑ m ∈ shell, ∑ r ∈ reps π, term p m π r := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ π : Partition, ∑ p ∈ mods, ∑ m ∈ shell, ∑ r ∈ reps π, term p m π r :=
      Finset.sum_comm
    _ = ∑ π : Partition, ∑ p ∈ mods, ∑ r ∈ reps π, ∑ m ∈ shell, term p m π r := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
    _ = ∑ π : Partition, ∑ r ∈ reps π, ∑ p ∈ mods, ∑ m ∈ shell, term p m π r := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro π _
      apply Finset.sum_congr rfl
      intro r hr
      simp_rw [hrow π r hr]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      ring

/-- The hypotheses describe the physical block window for each sampled record.
Only the merged block 12 is hit, and it is hit once. -/
theorem distinguished_window_bias (shell mods : Finset ℕ)
    (reps : Partition → Finset Representation) (mass : Partition → Representation → ℝ)
    (c : ℝ) (hshell : ∀ π r, r ∈ reps π → r.value ∈ shell)
    (hmods : ∀ π r, r ∈ reps π → ∀ p ∈ mods, Nat.Prime p ∧ r.integerAxis < p)
    (hpos : ∀ π r, r ∈ reps π → 0 < r.integerAxis)
    (hprime : ∀ π r, r ∈ reps π → ∀ q ∈ r.primeAxes, Nat.Prime q)
    (hwindow : ∀ π r, r ∈ reps π →
      (mods.filter (fun p => p ∈ r.primeAxes)).card = if π = .join12 then 1 else 0) :
    -(∑ p ∈ mods, ∑ m ∈ shell.filter (fun m => p ∣ m), supportedWeight c reps mass m) =
      c * ∑ r ∈ reps .join12, mass .join12 r := by
  classical
  rw [weighted_hit_eq_windowCount shell mods reps mass c hshell]
  have hcounts (π : Partition) (r : Representation) (hr : r ∈ reps π) :
      (mods.filter (fun p => p ∣ r.value)).card = if π = .join12 then 1 else 0 := by
    rw [window_divisors_eq_filter mods r (hmods π r hr) (hpos π r hr) (hprime π r hr)]
    exact hwindow π r hr
  have hrw (π : Partition) :
      (∑ r ∈ reps π, (mods.filter (fun p => p ∣ r.value)).card * mass π r) =
        if π = .join12 then ∑ r ∈ reps π, mass π r else 0 := by
    by_cases hp : π = .join12
    · subst π
      simp only [↓reduceIte]
      apply Finset.sum_congr rfl
      intro r hr
      simp [hcounts .join12 r hr]
    · simp only [hp, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro r hr
      simp [hcounts π r hr, hp]
  simp_rw [hrw, mul_ite, mul_zero]
  simp [coefficient_values.2.1]

theorem nonnegative_comparison (f : ℕ → ℝ) (hf : ∀ m, |f m| ≤ 1) :
    (∀ m, 0 ≤ 1 + f m) ∧ (∀ m, 0 ≤ 1 - f m) := by
  constructor
  · intro m
    linarith [(abs_le.mp (hf m)).1]
  · intro m
    linarith [(abs_le.mp (hf m)).2]

theorem comparison_difference (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ s, (1 + f m)) - (∑ m ∈ s, (1 - f m)) = 2 * ∑ m ∈ s, f m := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem reflected_class_iff_dvd {d N m : ℕ} (hm : m ≤ N) :
    (N - m) ≡ N [MOD d] ↔ d ∣ m := by
  rw [Nat.modEq_iff_dvd' (Nat.sub_le N m), Nat.sub_sub_self hm]

end CongruenceModel
