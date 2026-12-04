import GoldbachChowla.Source.SubsetBridge
import GoldbachChowla.Weight.FullSign
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

theorem smallPart_primeFactorsList (n d : ℕ) :
    (smallPart n d).primeFactorsList =
      d.primeFactorsList.filter (fun p => decide (p^16 < n)) := by
  exact primeFactorsList_prod_of_sublist d _ List.filter_sublist

theorem roughPart_primeFactorsList (n d : ℕ) :
    (roughPart n d).primeFactorsList =
      d.primeFactorsList.filter (fun p => decide (¬ p^16 < n)) := by
  exact primeFactorsList_prod_of_sublist d _ List.filter_sublist

theorem smallPart_ne_zero (n d : ℕ) : smallPart n d ≠ 0 := by
  apply List.prod_ne_zero
  intro hz
  have hp := Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp hz).1
  exact hp.ne_zero rfl

theorem roughPart_ne_zero (n d : ℕ) : roughPart n d ≠ 0 := by
  apply List.prod_ne_zero
  intro hz
  have hp := Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp hz).1
  exact hp.ne_zero rfl

theorem smallPart_coprime_roughPart (n d : ℕ) :
    (smallPart n d).Coprime (roughPart n d) := by
  unfold smallPart roughPart
  apply Nat.coprime_list_prod_left_iff.mpr
  intro p hp
  apply Nat.coprime_list_prod_right_iff.mpr
  intro q hq
  obtain ⟨hpmem, hps⟩ := List.mem_filter.mp hp
  obtain ⟨hqmem, hqr⟩ := List.mem_filter.mp hq
  apply (Nat.coprime_primes (Nat.prime_of_mem_primeFactorsList hpmem)
    (Nat.prime_of_mem_primeFactorsList hqmem)).2
  intro hpq
  subst q
  have hs : p^16 < n := by simpa using hps
  have hr : ¬ p^16 < n := by simpa using hqr
  exact hr hs

theorem prime_dvd_smallPart_iff (n d p : ℕ) (hd : d ≠ 0) (hp : p.Prime) :
    p ∣ smallPart n d ↔ p ∣ d ∧ p^16 < n := by
  rw [← Nat.mem_primeFactorsList_iff_dvd (smallPart_ne_zero n d) hp,
    smallPart_primeFactorsList, List.mem_filter]
  simp only [Nat.mem_primeFactorsList_iff_dvd hd hp, decide_eq_true_eq]

theorem prime_dvd_roughPart_iff (n d p : ℕ) (hd : d ≠ 0) (hp : p.Prime) :
    p ∣ roughPart n d ↔ p ∣ d ∧ n ≤ p^16 := by
  rw [← Nat.mem_primeFactorsList_iff_dvd (roughPart_ne_zero n d) hp,
    roughPart_primeFactorsList, List.mem_filter]
  simp only [Nat.mem_primeFactorsList_iff_dvd hd hp, decide_eq_true_eq, not_lt]

theorem smallPart_self_gt_one_iff (n : ℕ) (hn : n ≠ 0) :
    1 < smallPart n n ↔ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p^16 < n := by
  constructor
  · intro h
    obtain ⟨p, hp, hpd⟩ := Nat.ne_one_iff_exists_prime_dvd.mp (Nat.ne_of_gt h)
    exact ⟨p, hp, (prime_dvd_smallPart_iff n n p hn hp).mp hpd⟩
  · rintro ⟨p, hp, hpd, hs⟩
    have hdiv := (prime_dvd_smallPart_iff n n p hn hp).mpr ⟨hpd, hs⟩
    exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero (smallPart_ne_zero n n)) hdiv)

theorem smallPart_self_eq_one_iff_rough (n : ℕ) (hn : n ≠ 0) :
    smallPart n n = 1 ↔ AllPrimeFactorsRough n := by
  constructor
  · intro hs p hp hpd
    by_contra h
    have hgt := (smallPart_self_gt_one_iff n hn).mpr ⟨p, hp, hpd, lt_of_not_ge h⟩
    rw [hs] at hgt
    omega
  · intro hrough
    exact smallPart_eq_one_of_rough n n (dvd_refl n) hrough

theorem smallPart_dvd_of_dvd (n : ℕ) {d e : ℕ} (hde : d ∣ e) (he : e ≠ 0) :
    smallPart n d ∣ smallPart n e := by
  exact ((Nat.primeFactorsList_sublist_of_dvd hde he).filter
    (fun p => decide (p^16 < n))).prod_dvd_prod

theorem roughPart_dvd_of_dvd (n : ℕ) {d e : ℕ} (hde : d ∣ e) (he : e ≠ 0) :
    roughPart n d ∣ roughPart n e := by
  exact ((Nat.primeFactorsList_sublist_of_dvd hde he).filter
    (fun p => decide (¬ p^16 < n))).prod_dvd_prod

@[simp] theorem roughPart_smallPart (n d : ℕ) : roughPart n (smallPart n d) = 1 := by
  unfold roughPart
  rw [smallPart_primeFactorsList]
  change ((d.primeFactorsList.filter (fun p => decide (p^16 < n))).filter
    (fun p => decide (¬ p^16 < n))).prod = ([] : List ℕ).prod
  apply congrArg List.prod
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  have hs : p^16 < n := by simpa using (List.mem_filter.mp hp).2
  simp [hs]

@[simp] theorem smallPart_roughPart (n d : ℕ) : smallPart n (roughPart n d) = 1 := by
  unfold smallPart
  rw [roughPart_primeFactorsList]
  change ((d.primeFactorsList.filter (fun p => decide (¬ p^16 < n))).filter
    (fun p => decide (p^16 < n))).prod = ([] : List ℕ).prod
  apply congrArg List.prod
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  have hs : ¬ p^16 < n := by simpa using (List.mem_filter.mp hp).2
  simp [hs]

theorem roughPart_eq_one_of_dvd_smallPart (n a d : ℕ) (ha : a ∣ smallPart n d) :
    roughPart n a = 1 := by
  have h : roughPart n a ∣ 1 := by
    simpa using roughPart_dvd_of_dvd n ha (smallPart_ne_zero n d)
  exact Nat.dvd_one.mp h

theorem smallPart_eq_self_of_dvd_smallPart (n a d : ℕ) (ha : a ∣ smallPart n d) :
    smallPart n a = a := by
  have ha0 := Nat.ne_of_gt
    (Nat.pos_of_dvd_of_pos ha (Nat.pos_of_ne_zero (smallPart_ne_zero n d)))
  simpa [roughPart_eq_one_of_dvd_smallPart n a d ha] using smallPart_mul_roughPart n a ha0

theorem smallPart_eq_one_of_dvd_roughPart (n a d : ℕ) (ha : a ∣ roughPart n d) :
    smallPart n a = 1 := by
  have h : smallPart n a ∣ 1 := by
    simpa using smallPart_dvd_of_dvd n ha (roughPart_ne_zero n d)
  exact Nat.dvd_one.mp h

theorem roughPart_eq_self_of_dvd_roughPart (n a d : ℕ) (ha : a ∣ roughPart n d) :
    roughPart n a = a := by
  have ha0 := Nat.ne_of_gt
    (Nat.pos_of_dvd_of_pos ha (Nat.pos_of_ne_zero (roughPart_ne_zero n d)))
  simpa [smallPart_eq_one_of_dvd_roughPart n a d ha] using smallPart_mul_roughPart n a ha0

theorem smallPart_mul (n d e : ℕ) (hd : d ≠ 0) (he : e ≠ 0) :
    smallPart n (d*e) = smallPart n d * smallPart n e := by
  have hp := ((Nat.perm_primeFactorsList_mul hd he).filter
    (fun p => decide (p^16 < n))).prod_eq
  simpa only [List.filter_append, List.prod_append, smallPart] using hp

theorem roughPart_mul (n d e : ℕ) (hd : d ≠ 0) (he : e ≠ 0) :
    roughPart n (d*e) = roughPart n d * roughPart n e := by
  have hp := ((Nat.perm_primeFactorsList_mul hd he).filter
    (fun p => decide (¬ p^16 < n))).prod_eq
  simpa only [List.filter_append, List.prod_append, roughPart] using hp

theorem sum_divisors_coprime_product (m n : ℕ) (hmn : m.Coprime n) (f : ℕ → ℝ) :
    (∑ d ∈ (m*n).divisors, f d) =
      ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, f (a*b) := by
  classical
  have himage : ((m.divisors ×ˢ n.divisors).image (fun p : ℕ × ℕ => p.1*p.2)) =
      (m*n).divisors := by
    ext k
    constructor
    · intro hk
      obtain ⟨p, hp, hpk⟩ := Finset.mem_image.mp hk
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      apply Nat.mem_divisors.mpr
      constructor
      · rw [← hpk]
        exact Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb)
      · exact mul_ne_zero (Nat.ne_zero_of_mem_divisors ha) (Nat.ne_zero_of_mem_divisors hb)
    · intro hk
      obtain ⟨hkdvd, hmn0⟩ := Nat.mem_divisors.mp hk
      obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp hkdvd
      exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨ha, (mul_ne_zero_iff.mp hmn0).1⟩,
          Nat.mem_divisors.mpr ⟨hb, (mul_ne_zero_iff.mp hmn0).2⟩⟩, hab⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1*p.2)
      (↑(m.divisors ×ˢ n.divisors) : Set (ℕ × ℕ)) := by
    apply Finset.injOn_of_card_image_eq
    rw [himage, hmn.card_divisors_mul, Finset.card_product]
  calc
    _ = ∑ p ∈ m.divisors ×ˢ n.divisors, f (p.1*p.2) := by
      rw [← himage, Finset.sum_image hinj]
    _ = _ := by rw [Finset.sum_product]

theorem logVector_sublist_of_dvd (n d : ℕ) (hd : d ∣ n) (hn : n ≠ 0) :
    (logVector d n).Sublist (logVector n n) := by
  exact (Nat.primeFactorsList_sublist_of_dvd hd hn).map _

theorem logVector_mul_perm (a b : ℕ) (t : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (logVector (a*b) t).Perm (logVector a t ++ logVector b t) := by
  simpa only [logVector, List.map_append] using
    (Nat.perm_primeFactorsList_mul ha hb).map (fun p : ℕ => Real.log (p : ℝ) / Real.log t)

theorem weightLow_append_small_iff (S V : List ℝ)
    (hS : ∀ z ∈ S, 0 ≤ z ∧ z ≤ 1/8) (hZ : WeightZ (S ++ V)) :
    WeightLow (S ++ V) ↔ WeightLow V := by
  revert hS hZ
  induction S with
  | nil => intro _ _; simp
  | cons z S ih =>
      intro hS hZ
      have hz := hS z (by simp)
      have ht : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1/8 := fun x hx => hS x (by simp [hx])
      have htZ : WeightZ (S ++ V) := weightZ_sublist hZ (List.sublist_cons_self z _)
      exact (low_stable_under_small_coordinate hz.1 hz.2 hZ).trans (ih ht htZ)

theorem logVector_smallPart_coordinates (n d : ℕ) (hn : 1 < n) :
    ∀ z ∈ logVector (smallPart n d) n, 0 ≤ z ∧ z ≤ 1/8 := by
  intro z hz
  have hzpos := logVector_pos (smallPart n d) n (by exact_mod_cast hn) z hz
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
  rw [smallPart_primeFactorsList] at hp
  obtain ⟨hp', hs⟩ := List.mem_filter.mp hp
  have hprime := Nat.prime_of_mem_primeFactorsList hp'
  have hsmall : p^16 < n := by simpa using hs
  have hlog := (small_threshold_iff_log p n hprime.pos hn).mp hsmall
  exact ⟨le_of_lt hzpos, by linarith⟩

/-- On a coagulation, adding any of the actual small-prime coordinates
cannot cross the forbidden band. Thus the original divisor cutoff is automatic. -/
theorem integerDivisorWeight_eq_uncut_of_coagulation (n d : ℕ) (hn : 1 < n)
    (hd : d ∣ n) (hd0 : d ≠ 0) (hcoag : CoagulationRegion (logVector n n)) :
    integerDivisorWeight n d =
      muR (smallPart n d) * explicitWeight (logVector (roughPart n d) n) := by
  by_cases hg : explicitWeight (logVector (roughPart n d) n) = 0
  · simp [integerDivisorWeight, hg]
  · have hparts := logVector_mul_perm (smallPart n d) (roughPart n d) n
      (smallPart_ne_zero n d) (roughPart_ne_zero n d)
    rw [smallPart_mul_roughPart n d hd0] at hparts
    have hdZ := weightZ_sublist (weightZ_of_coagulation hcoag)
      (logVector_sublist_of_dvd n d hd (by omega))
    have hpartsZ := (weightZ_perm hparts).mp hdZ
    have hloR : WeightLow (logVector (roughPart n d) n) :=
      (explicitWeight_support hg).2.2
    have hloParts := (weightLow_append_small_iff _ _
      (logVector_smallPart_coordinates n d hn) hpartsZ).mpr hloR
    have hloD : (logVector d n).sum < weightTheta := by
      unfold WeightLow at hloParts
      rw [← hparts.sum_eq] at hloParts
      exact hloParts
    rw [logVector_sum d n hd0] at hloD
    have hcut : Real.log (d : ℝ) / Real.log (n : ℝ) ≤ (11/24 : ℝ) := by
      unfold weightTheta at hloD
      linarith
    have hc := (divisor_cutoff_iff_log d n (Nat.pos_of_ne_zero hd0) hn).mpr hcut
    simp [integerDivisorWeight, hc]

end GoldbachChowla
