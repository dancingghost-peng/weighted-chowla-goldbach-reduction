import RestrictedParity.Incidence
import GoldbachChowla.Analytic.SourceEffectiveFactors

/-! The two-small-divisors premise is discharged for the repository's actual
nonzero composite source at any logarithmic cutoff strictly above 7/16. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace GoldbachChowla.RestrictedParity

theorem two_small_coordinates {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (x : ι → ℝ) (t : ℝ)
    (hcard : 3 ≤ s.card) (hsum : ∑ i ∈ s, x i = 1)
    (hmin : ∀ i ∈ s, (1/8 : ℝ) < x i) (ht : (7/16 : ℝ) < t) :
    2 ≤ (s.filter (fun i => x i ≤ t)).card := by
  by_contra h
  have hshort : (s.filter (fun i => x i ≤ t)).card ≤ 1 := by omega
  have hpart := Finset.card_filter_add_card_filter_not (s := s) (fun i => x i ≤ t)
  have hlong : 1 < (s.filter (fun i => ¬ x i ≤ t)).card := by omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hlong
  have his : i ∈ s := (Finset.mem_filter.mp hi).1
  have hjs : j ∈ s := (Finset.mem_filter.mp hj).1
  have hix : t < x i := lt_of_not_ge (Finset.mem_filter.mp hi).2
  have hjx : t < x j := lt_of_not_ge (Finset.mem_filter.mp hj).2
  have hp : ({i,j} : Finset ι) ⊆ s := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> assumption
  have hrest : (s \ {i,j}).Nonempty := by
    apply Finset.card_pos.mp
    have := Finset.card_sdiff_of_subset hp
    have hpair : ({i,j} : Finset ι).card = 2 := by simp [hij]
    omega
  obtain ⟨k, hk⟩ := hrest
  have hks : k ∈ s := (Finset.mem_sdiff.mp hk).1
  have hne : k ≠ i ∧ k ≠ j := by simpa using (Finset.mem_sdiff.mp hk).2
  obtain ⟨hki, hkj⟩ := hne
  have hsub : ({i,j,k} : Finset ι) ⊆ s := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun l hl _ => (hmin l hl).le.trans' (by norm_num : (0:ℝ) ≤ 1/8))
  have hs : x i + x j + x k ≤ 1 := by
    simpa [hij, Ne.symm hki, Ne.symm hkj, hsum, add_assoc] using hle
  have hkx := hmin k hks
  linarith

theorem actual_composite_two_short_primes (shell : Shell) (N n Q : ℕ)
    (hF : actualSource shell N n ≠ 0) (hcomp : ¬ n.Prime)
    (hcut : (7/16 : ℝ) < Real.log Q / Real.log n) :
    2 ≤ (n.primeFactors.filter (fun p => p ≤ Q)).card := by
  have hs := actualSource_nonzero_sourceFactorSupport shell N n hF
  have hn : 1 < n := hs.2.2.1
  have hsq : Squarefree n := hs.2.2.2.2.1
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hQ : 0 < Q := by
    by_contra h
    have hz : Q = 0 := by omega
    simp [hz] at hcut
    linarith
  have hnodup := hsq.nodup_primeFactorsList
  have hcard : 3 ≤ n.primeFactors.card := by
    rw [← Nat.toFinset_factors, List.toFinset_card_of_nodup hnodup]
    exact (actualSource_composite_factor_count_range shell N n hF hcomp).1
  have hsum : ∑ p ∈ n.primeFactors, Real.log (p : ℝ) / Real.log n = 1 := by
    rw [← Nat.toFinset_factors, List.sum_toFinset _ hnodup]
    exact logVector_self_sum hn
  have hmin : ∀ p ∈ n.primeFactors, (1/8 : ℝ) < Real.log (p : ℝ) / Real.log n := by
    intro p hp
    apply actualSource_composite_coordinates_gt_eighth shell N n hF hcomp
    exact List.mem_map.mpr ⟨p, Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp, rfl⟩
  have h := two_small_coordinates n.primeFactors
    (fun p => Real.log (p : ℝ) / Real.log n) (Real.log Q / Real.log n)
    hcard hsum hmin hcut
  have hf : n.primeFactors.filter (fun p : ℕ => Real.log (p : ℝ) / Real.log n ≤
      Real.log Q / Real.log n) = n.primeFactors.filter (fun p => p ≤ Q) := by
    apply Finset.filter_congr
    intro p hp
    rw [div_le_div_iff_of_pos_right hlog,
      Real.log_le_log_iff (by exact_mod_cast Nat.pos_of_mem_primeFactors hp)
        (by exact_mod_cast hQ)]
    exact_mod_cast Iff.rfl
  rwa [hf] at h

def unitModuli (N Q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 Q).filter (fun q => q.Coprime N)

def smallUnitPrimes (N Q : ℕ) : Finset ℕ :=
  (unitModuli N Q).filter Nat.Prime

theorem logarithmic_cutoff_of_power (n Q : ℕ) (hn : 1 < n)
    (hpower : n ^ 7 < Q ^ 16) :
    (7/16:ℝ) < Real.log Q / Real.log n := by
  have hQ : 0 < Q := by
    by_contra h
    have : Q = 0 := by omega
    simp [this] at hpower
  have h := Real.log_lt_log
    (by positivity : (0:ℝ) < (n:ℝ)^7)
    (by exact_mod_cast hpower : (n:ℝ)^7 < (Q:ℝ)^16)
  rw [Real.log_pow, Real.log_pow] at h
  have hp : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn)
  apply (lt_div_iff₀ hp).mpr
  norm_num at h ⊢
  linarith

/-- The literal arithmetic bridge retains the original source and its unit mask. -/
theorem actual_source_error_lower (shell : Shell) (N Q : ℕ) (s : Finset ℕ)
    (a b : ℕ → ℝ) (hQ : 1 ≤ Q)
    (ha : ∀ n ∈ s, 0 ≤ a n) (hb : ∀ n ∈ s, 0 ≤ b n)
    (haPrime : ∀ n ∈ s, a n ≠ 0 → n.Prime ∧ Q < n)
    (hbSource : ∀ n ∈ s, b n ≠ 0 → actualSource shell N n ≠ 0 ∧ ¬n.Prime)
    (hcut : ∀ n ∈ s, b n ≠ 0 → (7/16:ℝ) < Real.log Q / Real.log n) :
    2 * mass s b + |mass s b - mass s a| ≤
      fullError s (unitModuli N Q) (fun n => b n - a n) := by
  apply one_sided_error_lower s (unitModuli N Q) (smallUnitPrimes N Q) a b
  · simp [unitModuli, hQ]
  · exact Finset.filter_subset _ _
  · simp [smallUnitPrimes, Nat.not_prime_one]
  · exact ha
  · exact hb
  · intro q hq n hn hdiv
    by_contra hdel
    obtain ⟨hp, hgt⟩ := haPrime n hn hdel
    have hqprime := (Finset.mem_filter.mp hq).2
    have hqn := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have heq : q = n := (Nat.dvd_prime hp).mp hdiv |>.resolve_left hqprime.ne_one
    have : q ≤ Q := (Finset.mem_Icc.mp hqn).2
    omega
  · intro n hn hbn
    obtain ⟨hF, hc⟩ := hbSource n hn hbn
    have hsmall := actual_composite_two_short_primes shell N n Q hF hc (hcut n hn hbn)
    apply hsmall.trans (Finset.card_le_card _)
    intro p hp
    obtain ⟨hpn, hpQ⟩ := Finset.mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hpn
    have hunit := (actualSource_nonzero_sourceFactorSupport shell N n hF).2.1
    have hcop : p.Coprime N := hunit.of_dvd_left (Nat.dvd_of_mem_primeFactors hpn)
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.one_le, hpQ⟩, hcop⟩, hprime⟩
    · exact Nat.dvd_of_mem_primeFactors hpn

def compositeCapacity (shell : Shell) (N n : ℕ) : ℝ :=
  if n.Prime then 0 else -actualSource shell N n

/-- Nonnegative reductions of the actual composite loss discharge the support
premise; the cutoff and the prime-deletion shell condition remain explicit. -/
theorem actual_capacity_error_lower (shell : Shell) (N Q : ℕ) (s : Finset ℕ)
    (a b : ℕ → ℝ) (hQ : 1 ≤ Q)
    (ha : ∀ n ∈ s, 0 ≤ a n) (hb : ∀ n ∈ s, 0 ≤ b n)
    (haBound : ∀ n ∈ s, a n ≤ primeWeight n)
    (hbBound : ∀ n ∈ s, b n ≤ compositeCapacity shell N n)
    (hprimeShell : ∀ n ∈ s, n.Prime → Q < n)
    (hcut : ∀ n ∈ s, b n ≠ 0 → (7/16:ℝ) < Real.log Q / Real.log n) :
    2 * mass s b + |mass s b - mass s a| ≤
      fullError s (unitModuli N Q) (fun n => b n - a n) := by
  apply actual_source_error_lower shell N Q s a b hQ ha hb
  · intro n hn hdel
    have hp : n.Prime := by
      by_contra hc
      have h := haBound n hn
      simp [primeWeight, hc] at h
      exact hdel (le_antisymm h (ha n hn))
    exact ⟨hp, hprimeShell n hn hp⟩
  · intro n hn hbn
    have hc : ¬n.Prime := by
      intro hp
      have h := hbBound n hn
      simp [compositeCapacity, hp] at h
      exact hbn (le_antisymm h (hb n hn))
    refine ⟨?_, hc⟩
    intro hzero
    have h := hbBound n hn
    simp [compositeCapacity, hc, hzero] at h
    exact hbn (le_antisymm h (hb n hn))
  · exact hcut

end GoldbachChowla.RestrictedParity
