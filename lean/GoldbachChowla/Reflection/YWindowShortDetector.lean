import GoldbachChowla.Reflection.YWindowFinite
import Mathlib.Data.Nat.Factorization.PrimePow

/-! Exact finite short-detector and signed-tail identities. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla.YWindow

/-- The normalized short Möbius detector, with its integer cutoff retained. -/
def shortDetector (v X : ℕ) : ℝ :=
  (∑ d ∈ v.divisors, if d ≤ X then
    muR d * Real.log ((v / d : ℕ) : ℝ) else 0) / Real.log v

theorem shortDetector_prime {p X : ℕ} (hp : p.Prime) (hX : 1 ≤ X) (hXp : X < p) :
    shortDetector p X = 1 := by
  have hlog : Real.log (p : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  simp [shortDetector, hp.divisors, Ne.symm hp.ne_one, hX,
    not_le.mpr hXp, muR, hlog]

/-- A rough integer gives the same short value as a prime. This statement
uses the literal condition that every retained divisor is one. -/
theorem shortDetector_rough {v X : ℕ} (hv : 1 < v) (hX : 1 ≤ X)
    (hrough : ∀ d, d ∣ v → d ≤ X → d = 1) :
    shortDetector v X = 1 := by
  have hn : v ≠ 0 := by omega
  have hlog : Real.log (v : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hv)).ne'
  have hsum : (∑ d ∈ v.divisors, if d ≤ X then
      muR d * Real.log ((v / d : ℕ) : ℝ) else 0) = Real.log v := by
    rw [← Finset.sum_filter]
    have hfilter : v.divisors.filter (fun d => d ≤ X) = {1} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hd, _⟩, hdx⟩
        exact hrough d hd hdx
      · rintro rfl
        exact ⟨⟨one_dvd _, hn⟩, hX⟩
    simp [hfilter, muR]
  rw [shortDetector, hsum, div_self hlog]

theorem shortDetector_of_minFac {v X : ℕ} (hv : 1 < v) (hX : 1 ≤ X)
    (hrough : X < v.minFac) : shortDetector v X = 1 := by
  apply shortDetector_rough hv hX
  intro d hd hdx
  by_contra hd1
  have hd0 : d ≠ 0 := by
    intro h
    subst d
    simp at hd
    omega
  have hp := Nat.minFac_prime hd1
  have hpv : d.minFac ∣ v := (Nat.minFac_dvd d).trans hd
  have hvp := Nat.minFac_le_of_dvd hp.two_le hpv
  have hpd : d.minFac ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) (Nat.minFac_dvd d)
  omega

/-- The untruncated divisor sum is exactly the von Mangoldt function. -/
theorem full_moebius_log_quotient (v : ℕ) :
    (∑ d ∈ v.divisors, muR d * Real.log ((v / d : ℕ) : ℝ)) =
      ArithmeticFunction.vonMangoldt v := by
  have hm := congrArg (fun f : ArithmeticFunction ℝ => f v)
    ArithmeticFunction.moebius_mul_log_eq_vonMangoldt
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.log_apply] at hm
  rw [Nat.sum_divisorsAntidiagonal
    (fun i j => (ArithmeticFunction.moebius i : ℝ) * Real.log j)] at hm
  simpa only [muR] using hm

theorem shortDetector_full {v X : ℕ} (hX : v ≤ X) :
    shortDetector v X = ArithmeticFunction.vonMangoldt v / Real.log v := by
  have hretained : ∀ d ∈ v.divisors, d ≤ X := by
    intro d hd
    have hn : v ≠ 0 := (Nat.mem_divisors.mp hd).2
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors hd)).trans hX
  have hsum : (∑ d ∈ v.divisors, if d ≤ X then
      muR d * Real.log ((v / d : ℕ) : ℝ) else 0) =
      ∑ d ∈ v.divisors, muR d * Real.log ((v / d : ℕ) : ℝ) := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [ite_eq_left (hretained d hd)]
  unfold shortDetector
  rw [hsum, full_moebius_log_quotient]

theorem full_moebius_log_zero_of_two_prime_divisors
    {v p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpv : p ∣ v) (hqv : q ∣ v) :
    (∑ d ∈ v.divisors, muR d * Real.log ((v / d : ℕ) : ℝ)) = 0 := by
  rw [full_moebius_log_quotient, ArithmeticFunction.vonMangoldt_eq_zero_iff]
  intro hpow
  obtain ⟨r, _, huniq⟩ := isPrimePow_iff_unique_prime_dvd.mp hpow
  exact hpq ((huniq p ⟨hp, hpv⟩).trans (huniq q ⟨hq, hqv⟩).symm)

theorem moebius_divisor_sum_zero {d : ℕ} (hd : d ≠ 1) :
    (∑ e ∈ d.divisors, muR e) = 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f d)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  rw [ArithmeticFunction.coe_mul_zeta_apply] at h
  simpa [muR, hd, ArithmeticFunction.one_apply] using h

theorem moebius_log_shift_sum {d : ℕ} (hd : d ≠ 1) (L : ℝ) :
    (∑ e ∈ d.divisors, muR e * (L - Real.log e)) =
      ArithmeticFunction.vonMangoldt d := by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, moebius_divisor_sum_zero hd, zero_mul]
  have h := ArithmeticFunction.sum_moebius_mul_log_eq (n := d)
  change (∑ e ∈ d.divisors, muR e * Real.log e) =
    -ArithmeticFunction.vonMangoldt d at h
  rw [h]
  ring

/-- If the retained divisors are precisely those of a small cofactor,
the numerator is its von Mangoldt weight, even with a different ambient logarithm. -/
theorem shortDetector_small_cofactor {v d X : ℕ} (hv : v ≠ 0) (hd : d ≠ 1)
    (hdiv : ∀ e, e ∣ v ∧ e ≤ X ↔ e ∈ d.divisors) :
    shortDetector v X = ArithmeticFunction.vonMangoldt d / Real.log v := by
  have hsum : (∑ e ∈ v.divisors, if e ≤ X then
      muR e * Real.log ((v / e : ℕ) : ℝ) else 0) =
      ∑ e ∈ d.divisors, muR e * (Real.log v - Real.log e) := by
    rw [← Finset.sum_filter]
    have hfilter : v.divisors.filter (fun e => e ≤ X) = d.divisors := by
      ext e
      simp [Nat.mem_divisors, hv, ← hdiv e]
    rw [hfilter]
    apply Finset.sum_congr rfl
    intro e he
    have hev : e ∣ v := ((hdiv e).mpr he).1
    have he0 : e ≠ 0 := by
      intro hz
      subst e
      exact hv (by simpa using hev)
    rw [Nat.cast_div hev (by exact_mod_cast he0),
      Real.log_div (by exact_mod_cast hv) (by exact_mod_cast he0)]
  rw [shortDetector, hsum, moebius_log_shift_sum hd]

theorem shortDetector_small_times_rough {d b X : ℕ}
    (hd : 1 < d) (hb : 1 < b) (hdX : d ≤ X) (hbX : X < b.minFac) :
    shortDetector (d*b) X = ArithmeticFunction.vonMangoldt d / Real.log (d*b : ℕ) := by
  have hd0 : d ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  apply shortDetector_small_cofactor (mul_ne_zero hd0 hb0) (by omega)
  intro e
  constructor
  · rintro ⟨hev, heX⟩
    obtain ⟨a, c, had, hcb, he⟩ := Nat.dvd_mul.mp hev
    have ha : 0 < a := Nat.pos_of_dvd_of_pos had (by omega)
    have hcX : c ≤ X := (Nat.le_mul_of_pos_left c ha).trans (he ▸ heX)
    have hc1 : c = 1 := by
      by_contra hc
      have hpc := Nat.minFac_prime hc
      have hpb : c.minFac ∣ b := (Nat.minFac_dvd c).trans hcb
      have hbc := Nat.minFac_le_of_dvd hpc.two_le hpb
      have hc0 : c ≠ 0 := by
        intro hz
        subst c
        simp at hcb
        omega
      have hcc := Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) (Nat.minFac_dvd c)
      omega
    have hed : e ∣ d := by
      rw [← he, hc1, mul_one]
      exact had
    exact Nat.mem_divisors.mpr ⟨hed, hd0⟩
  · intro he
    have hed := Nat.dvd_of_mem_divisors he
    have he_le := Nat.le_of_dvd (by omega : 0 < d) hed
    exact ⟨hed.trans (dvd_mul_right d b), he_le.trans hdX⟩

/-- The finite discrepancy has no limiting or distribution assumption. -/
theorem detector_weighted_decomposition {ι : Type*} (s : Finset ι)
    (w actual approx : ι → ℝ) :
    (∑ i ∈ s, w i * actual i) =
      (∑ i ∈ s, w i * approx i) +
        ∑ i ∈ s, w i * (actual i - approx i) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem box_discrepancy_eq_neg {ι : Type*} (s : Finset ι)
    (w actual approx : ι → ℝ)
    (hactual : ∀ i ∈ s, actual i = 0) (happrox : ∀ i ∈ s, approx i = 1) :
    (∑ i ∈ s, w i * (actual i - approx i)) = -∑ i ∈ s, w i := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hactual i hi, happrox i hi]
  ring

theorem off_box_exact_accounting (A D S E Eout : ℝ)
    (hdecomp : D = S + E) (hbox : E = -A + Eout) :
    A + D = S + Eout := by
  linarith

/-- Large signed tail and the first four displayed layers share the same
common term. Their cancellation is an exact identity. -/
theorem marked_tail_recombination (A D S Eout K initial tail : ℝ)
    (hdecomp : Eout = D + A - S)
    (hinitial : initial = D + A + K)
    (htail : tail = -S - K) :
    initial + tail = Eout := by
  linarith

end GoldbachChowla.YWindow
