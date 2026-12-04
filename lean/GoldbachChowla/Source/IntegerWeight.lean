import GoldbachChowla.Reflection.Definitions
import GoldbachChowla.Weight.ExplicitWeight
import Mathlib.Data.Nat.Factors
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.List

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

/-- Prime factors retain their multiplicities and their increasing order. -/
def logVector (m : ℕ) (t : ℝ) : List ℝ :=
  m.primeFactorsList.map (fun p : ℕ => Real.log (p : ℝ) / Real.log t)

/-- Each occurrence of a prime is placed on the same side of the threshold.
The integer comparison is the sixteenth-power form of `p < n^(1/16)`. -/
def smallPart (n d : ℕ) : ℕ :=
  (d.primeFactorsList.filter (fun p => decide (p^16 < n))).prod

def roughPart (n d : ℕ) : ℕ :=
  (d.primeFactorsList.filter (fun p => decide (¬ p^16 < n))).prod

/-- The cutoff uses the exact integer comparison `d^24 ≤ n^11`. -/
def integerDivisorWeight (n d : ℕ) : ℝ :=
  if d^24 ≤ n^11 then
    muR (smallPart n d) * explicitWeight (logVector (roughPart n d) n)
  else 0

def integerWeight (n : ℕ) : ℝ :=
  if n ≤ 1 then 0 else ∑ d ∈ n.divisors, integerDivisorWeight n d

def exceptionalComposite (s : Shell) (N n : ℕ) : Prop :=
  shellMem s N n ∧ ¬ n.Prime ∧ CoagulationRegion (logVector n n)

/-- Equality at the threshold belongs to the rough side. -/
def largeSquareCorrection (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ n ≤ p^16 ∧ p^2 ∣ n

def sourceRegion (s : Shell) (N n : ℕ) : Prop :=
  (shellMem s N n ∧ n.Prime) ∨
    (exceptionalComposite s N n ∧ ¬ largeSquareCorrection n)

/-- The actual fixed signed source, with shell and unit projections retained. -/
def actualSource (s : Shell) : Source := by
  classical
  exact fun N n => if shellMem s N n ∧ n.Coprime N ∧ sourceRegion s N n
    then Real.log n * integerWeight n else 0

@[simp] theorem logVector_one (t : ℝ) : logVector 1 t = [] := by
  simp [logVector]

@[simp] theorem smallPart_one (n : ℕ) : smallPart n 1 = 1 := by
  simp [smallPart]

@[simp] theorem roughPart_one (n : ℕ) : roughPart n 1 = 1 := by
  simp [roughPart]

theorem smallPart_mul_roughPart (n d : ℕ) (hd : d ≠ 0) :
    smallPart n d * roughPart n d = d := by
  have h := List.prod_map_filter_mul_prod_map_filter_not
    (fun p : ℕ => p^16 < n) (fun p : ℕ => p) d.primeFactorsList
  calc
    smallPart n d * roughPart n d = d.primeFactorsList.prod := by
      simpa [smallPart, roughPart] using h
    _ = d := Nat.prod_primeFactorsList hd

theorem smallPart_dvd (n d : ℕ) (hd : d ≠ 0) : smallPart n d ∣ d := by
  exact ⟨roughPart n d, (smallPart_mul_roughPart n d hd).symm⟩

theorem roughPart_dvd (n d : ℕ) (hd : d ≠ 0) : roughPart n d ∣ d := by
  refine ⟨smallPart n d, ?_⟩
  rw [mul_comm]
  exact (smallPart_mul_roughPart n d hd).symm

theorem logVector_length (m : ℕ) (t : ℝ) :
    (logVector m t).length = m.primeFactorsList.length := by
  simp [logVector]

theorem sum_log_div_prime_list (l : List ℕ) (t : ℝ)
    (hl : ∀ p ∈ l, p ≠ 0) :
    (l.map (fun p : ℕ => Real.log (p : ℝ) / Real.log t)).sum =
      Real.log (l.prod : ℝ) / Real.log t := by
  revert hl
  induction l with
  | nil => intro _; simp
  | cons p l ih =>
      intro hl
      have hp : p ≠ 0 := hl p (by simp)
      have htail : ∀ q ∈ l, q ≠ 0 := fun q hq => hl q (by simp [hq])
      have hprod : l.prod ≠ 0 := List.prod_ne_zero (by
        intro hz
        exact htail 0 hz rfl)
      simp only [List.map_cons, List.sum_cons, List.prod_cons, Nat.cast_mul]
      rw [ih htail, Real.log_mul (by exact_mod_cast hp) (by exact_mod_cast hprod), add_div]

theorem logVector_sum (m : ℕ) (t : ℝ) (hm : m ≠ 0) :
    (logVector m t).sum = Real.log m / Real.log t := by
  unfold logVector
  have h := sum_log_div_prime_list m.primeFactorsList t (fun p hp =>
    (Nat.prime_of_mem_primeFactorsList hp).ne_zero)
  simpa [Nat.prod_primeFactorsList hm] using h

theorem logVector_self_sum {m : ℕ} (hm : 1 < m) : (logVector m m).sum = 1 := by
  rw [logVector_sum m m (by omega)]
  exact div_self (ne_of_gt (Real.log_pos (by exact_mod_cast hm)))

theorem logVector_pos (m : ℕ) (t : ℝ) (ht : 1 < t) :
    ∀ v ∈ logVector m t, 0 < v := by
  intro v hv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
  have hprime := Nat.prime_of_mem_primeFactorsList hp
  exact div_pos (Real.log_pos (by exact_mod_cast hprime.one_lt)) (Real.log_pos ht)

theorem small_threshold_iff_log (p n : ℕ) (hp : 0 < p) (hn : 1 < n) :
    p^16 < n ↔ Real.log (p : ℝ) / Real.log (n : ℝ) < (1/16 : ℝ) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  constructor
  · intro h
    have hR : (p : ℝ)^16 < n := by exact_mod_cast h
    have hl := Real.log_lt_log (pow_pos hpR 16) hR
    rw [Real.log_pow] at hl
    apply (div_lt_iff₀ hlog).2
    norm_num at hl ⊢
    nlinarith
  · intro h
    have hl : Real.log ((p : ℝ)^16) < Real.log (n : ℝ) := by
      rw [Real.log_pow]
      have h' := (div_lt_iff₀ hlog).1 h
      norm_num at h' ⊢
      nlinarith
    have hR := (Real.log_lt_log_iff (pow_pos hpR 16) hnR).1 hl
    exact_mod_cast hR

theorem divisor_cutoff_iff_log (d n : ℕ) (hd : 0 < d) (hn : 1 < n) :
    d^24 ≤ n^11 ↔ Real.log (d : ℝ) / Real.log (n : ℝ) ≤ (11/24 : ℝ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  constructor
  · intro h
    have hR : (d : ℝ)^24 ≤ (n : ℝ)^11 := by exact_mod_cast h
    have hl := Real.log_le_log (pow_pos hdR 24) hR
    rw [Real.log_pow, Real.log_pow] at hl
    apply (div_le_iff₀ hlog).2
    norm_num at hl ⊢
    nlinarith
  · intro h
    have hl : Real.log ((d : ℝ)^24) ≤ Real.log ((n : ℝ)^11) := by
      rw [Real.log_pow, Real.log_pow]
      have h' := (div_le_iff₀ hlog).1 h
      norm_num at h' ⊢
      nlinarith
    have hR := (Real.log_le_log_iff (pow_pos hdR 24) (pow_pos hnR 11)).1 hl
    exact_mod_cast hR

theorem integerDivisorWeight_one (n : ℕ) (hn : 0 < n) :
    integerDivisorWeight n 1 = 1 := by
  simp [integerDivisorWeight, muR, explicitWeight_empty, Nat.ne_of_gt hn]

theorem integerDivisorWeight_prime_self {p : ℕ} (hp : p.Prime) :
    integerDivisorWeight p p = 0 := by
  have hc : ¬ p^24 ≤ p^11 :=
    not_le.mpr (Nat.pow_lt_pow_right hp.one_lt (by decide))
  simp [integerDivisorWeight, hc]

theorem integerWeight_prime {p : ℕ} (hp : p.Prime) : integerWeight p = 1 := by
  unfold integerWeight
  rw [if_neg (not_le.mpr hp.one_lt), hp.divisors]
  rw [Finset.sum_pair (Ne.symm hp.ne_one), integerDivisorWeight_one p hp.pos,
    integerDivisorWeight_prime_self hp]
  norm_num

@[simp] theorem integerWeight_zero : integerWeight 0 = 0 := by simp [integerWeight]

@[simp] theorem integerWeight_one : integerWeight 1 = 0 := by simp [integerWeight]

end GoldbachChowla
