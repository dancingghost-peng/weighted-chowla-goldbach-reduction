import GoldbachChowla.Source.IntegerWeight
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic

/-! Finite identities for the original hard five-prime window and the
modified source detector. No distribution or limiting assertion is used here. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla.YWindow

def lower : Fin 4 → ℝ := ![(101 : ℝ)/1000, 107/1000, 116/1000, 177/1000]
def upper : Fin 4 → ℝ := ![(106 : ℝ)/1000, 113/1000, 121/1000, 184/1000]

def InWindow (x : Fin 4 → ℝ) : Prop := ∀ i, lower i ≤ x i ∧ x i ≤ upper i

def lastCoordinate (x : Fin 4 → ℝ) : ℝ := 1 - ∑ i, x i
def mark (t : ℝ) : ℝ := t / (1 - t)

/-- The negative original hard kernel, normalized by the partner logarithm. -/
def kernel (x : Fin 4 → ℝ) : ℝ :=
  3 * lastCoordinate x - 1 +
    ∑ i, (2 + lastCoordinate x - 2 * x i) * mark (x i)

/-- The four high-pair contributions in the local proof, before collection. -/
def highPairKernel (x : Fin 4 → ℝ) : ℝ :=
  (∑ i : Fin 4, (
    (lastCoordinate x + x i) * ((∑ j, mark (x j)) - mark (x i)) +
    (1 - lastCoordinate x - x i) * (mark (x i) + mark (lastCoordinate x)))) - 1

theorem highPairKernel_eq_kernel (x : Fin 4 → ℝ) (hd : lastCoordinate x ≠ 1) :
    highPairKernel x = kernel x := by
  have hd' : 1 - lastCoordinate x ≠ 0 := sub_ne_zero.mpr (Ne.symm hd)
  unfold highPairKernel kernel mark
  simp only [Fin.sum_univ_four]
  field_simp [hd']
  unfold lastCoordinate
  simp only [Fin.sum_univ_four]
  ring

theorem coordinate_bounds {x : Fin 4 → ℝ} (hx : InWindow x) (i : Fin 4) :
    (101 : ℝ)/1000 ≤ x i ∧ x i ≤ 184/1000 := by
  obtain ⟨ha, hb⟩ := hx i
  fin_cases i <;> norm_num [lower, upper] at ha hb ⊢ <;> constructor <;> linarith

theorem lastCoordinate_bounds {x : Fin 4 → ℝ} (hx : InWindow x) :
    (476 : ℝ)/1000 ≤ lastCoordinate x ∧ lastCoordinate x ≤ 499/1000 := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  norm_num [lower, upper] at h0 h1 h2 h3
  unfold lastCoordinate
  simp only [Fin.sum_univ_four]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

theorem kernel_lower {x : Fin 4 → ℝ} (hx : InWindow x) :
    (1454048 : ℝ)/1000000 ≤ kernel x := by
  have hd := lastCoordinate_bounds hx
  have hterm : ∀ i : Fin 4, (2108 : ℝ)/1000 * x i ≤
      (2 + lastCoordinate x - 2 * x i) * mark (x i) := by
    intro i
    obtain ⟨ha, hb⟩ := coordinate_bounds hx i
    have h0 : 0 ≤ x i := by linarith
    have hdiv : x i ≤ mark (x i) := by
      rw [mark, le_div_iff₀ (by linarith : 0 < 1 - x i)]
      nlinarith [sq_nonneg (x i)]
    have hcoeff : (2108 : ℝ)/1000 ≤ 2 + lastCoordinate x - 2 * x i := by
      linarith [hd.1]
    exact (mul_le_mul_of_nonneg_right hcoeff h0).trans
      (mul_le_mul_of_nonneg_left hdiv (by linarith))
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  rw [← Finset.mul_sum] at hsum
  have hlast : lastCoordinate x = 1 - ∑ i, x i := rfl
  unfold kernel
  linarith only [hsum, hlast, hd.1, hd.2]

def detectorCoefficient (n lowerCut d : ℕ) : ℝ :=
  if lowerCut < d then Real.log n else Real.log n - Real.log d

/-- The paper's lower cut is `⌊n^(7/16)⌋`; the finite identities work for
any lower cut satisfying the stated comparisons. -/
def detector (n K lowerCut : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, if d ≤ K then muR d * detectorCoefficient n lowerCut d else 0

theorem detector_prime {p K lowerCut : ℕ}
    (hp : p.Prime) (hK : 1 ≤ K) (hk : K < p) :
    detector p K lowerCut = Real.log p := by
  simp [detector, hp.divisors, Ne.symm hp.ne_one, hK, not_le.mpr hk,
    detectorCoefficient, muR]

/-- The finite normal form used on the semiprime and three-prime patches. -/
theorem detector_of_truncated_divisors (n K lowerCut : ℕ) (D : Finset ℕ)
    (hD : ∀ d : ℕ, d ∈ D ↔ d ∣ n ∧ d ≤ K) (hn : n ≠ 0) :
    detector n K lowerCut = ∑ d ∈ D, muR d * detectorCoefficient n lowerCut d := by
  unfold detector
  rw [← Finset.sum_filter]
  congr 1
  ext d
  simp [hD, Nat.mem_divisors, hn]

private theorem divisors_two_marker {p q K : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hK : p ≤ K) (hqK : K < q) :
    ∀ d : ℕ, d ∈ ({1, p} : Finset ℕ) ↔ d ∣ p * q ∧ d ≤ K := by
  intro d
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨one_dvd _, hp.one_lt.le.trans hK⟩
    · exact ⟨dvd_mul_right _ _, hK⟩
  · intro ⟨hd, hdK⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
    rcases (Nat.dvd_prime hp).mp ha with ha' | ha' <;>
      rcases (Nat.dvd_prime hq).mp hb with hb' | hb' <;> subst a <;> subst b
    · simp
    · simp at hdK
      omega
    · simp
    · exact (not_le_of_gt hqK ((Nat.le_mul_of_pos_left q hp.pos).trans hdK)).elim

theorem detector_semiprime_cancel {p q K lowerCut : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hK : p ≤ K) (hqK : K < q) (hlow : lowerCut < p) :
    detector (p*q) K lowerCut = 0 := by
  rw [detector_of_truncated_divisors _ _ _ _ (divisors_two_marker hp hq hK hqK)
    (mul_ne_zero hp.ne_zero hq.ne_zero)]
  simp [Ne.symm hp.ne_one, detectorCoefficient, hlow, muR,
    ArithmeticFunction.moebius_apply_prime hp]

theorem detector_semiprime_credited_smaller {p q K lowerCut : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hK : p ≤ K) (hqK : K < q) (hlow : p ≤ lowerCut) :
    detector (p*q) K lowerCut = Real.log p := by
  rw [detector_of_truncated_divisors _ _ _ _ (divisors_two_marker hp hq hK hqK)
    (mul_ne_zero hp.ne_zero hq.ne_zero)]
  simp [Ne.symm hp.ne_one, detectorCoefficient, not_lt.mpr hlow, muR,
    ArithmeticFunction.moebius_apply_prime hp]

theorem detector_semiprime_beyond_cut {p q K lowerCut : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hK : 1 ≤ K) (hpK : K < p) (hqK : K < q) :
    detector (p*q) K lowerCut = Real.log (p*q : ℕ) := by
  have hD : ∀ d : ℕ, d ∈ ({1} : Finset ℕ) ↔ d ∣ p * q ∧ d ≤ K := by
    intro d
    simp only [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨one_dvd _, hK⟩
    · intro ⟨hd, hdK⟩
      obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
      rcases (Nat.dvd_prime hp).mp ha with ha' | ha' <;>
        rcases (Nat.dvd_prime hq).mp hb with hb' | hb' <;> subst a <;> subst b
      · norm_num
      · simp at hdK
        omega
      · simp at hdK
        omega
      · exact (not_le_of_gt hqK ((Nat.le_mul_of_pos_left q hp.pos).trans hdK)).elim
  rw [detector_of_truncated_divisors _ _ _ _ hD (mul_ne_zero hp.ne_zero hq.ne_zero)]
  simp [detectorCoefficient, muR]

private theorem truncated_divisors_three {p q P K : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hP : P.Prime) (hsmall : p*q ≤ K) (hbig : K < P) :
    ∀ d : ℕ, d ∈ ({1, p, q, p*q} : Finset ℕ) ↔ d ∣ (p*q)*P ∧ d ≤ K := by
  intro d
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hh
    rcases hh with hd | hd | hd | hd <;> subst d
    · exact ⟨one_dvd _, (Nat.succ_le_of_lt (Nat.mul_pos hp.pos hq.pos)).trans hsmall⟩
    · exact ⟨(dvd_mul_right p q).trans (dvd_mul_right _ _),
        (Nat.le_mul_of_pos_right p hq.pos).trans hsmall⟩
    · exact ⟨(dvd_mul_left q p).trans (dvd_mul_right _ _),
        (Nat.le_mul_of_pos_left q hp.pos).trans hsmall⟩
    · exact ⟨dvd_mul_right _ _, hsmall⟩
  · intro ⟨hd, hdK⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
    rcases (Nat.dvd_prime hP).mp hb with hb' | hb' <;> subst b
    · simp only [mul_one] at *
      obtain ⟨v, w, hv, hw, rfl⟩ := Nat.dvd_mul.mp ha
      rcases (Nat.dvd_prime hp).mp hv with hv' | hv' <;>
        rcases (Nat.dvd_prime hq).mp hw with hw' | hw' <;> subst v <;> subst w <;> simp
    · have ha0 : 0 < a := Nat.pos_of_dvd_of_pos ha (Nat.mul_pos hp.pos hq.pos)
      exact (not_le_of_gt hbig ((Nat.le_mul_of_pos_left P ha0).trans hdK)).elim

/-- The paper's transferred positive three-prime example, verified on actual
integer divisors for any distinct small primes and a larger prime satisfying
the same cutoff conditions. -/
theorem detector_three_factor_transfer {p q P K lowerCut : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hP : P.Prime) (hpq : p ≠ q)
    (hsmall : p*q ≤ K) (hbig : K < P)
    (hpLow : p ≤ lowerCut) (hqLow : q ≤ lowerCut) (hmid : lowerCut < p*q) :
    detector ((p*q)*P) K lowerCut = Real.log (p*q : ℕ) := by
  have hpp : p < p*q := by nlinarith [hp.pos, hq.two_le]
  have hqq : q < p*q := by nlinarith [hq.pos, hp.two_le]
  have hm : muR (p*q) = 1 := by
    unfold muR
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      ((Nat.coprime_primes hp hq).2 hpq)]
    simp [ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_prime hq]
  rw [detector_of_truncated_divisors _ _ _ _ (truncated_divisors_three hp hq hP hsmall hbig)
    (mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hP.ne_zero)]
  have hone : (1 : ℕ) ∉ ({p, q, p*q} : Finset ℕ) := by
    have hgt := hp.one_lt.trans hpp
    simp [Ne.symm hp.ne_one, Ne.symm hq.ne_one, ne_of_lt hgt]
  have hpmem : p ∉ ({q, p*q} : Finset ℕ) := by simp [hpq, ne_of_lt hpp]
  have hqmem : q ∉ ({p*q} : Finset ℕ) := by simp [ne_of_lt hqq]
  rw [Finset.sum_insert hone, Finset.sum_insert hpmem, Finset.sum_insert hqmem,
    Finset.sum_singleton]
  have h1 : muR 1 = 1 := by simp [muR]
  have hmp : muR p = -1 := by simp [muR, ArithmeticFunction.moebius_apply_prime hp]
  have hmq : muR q = -1 := by simp [muR, ArithmeticFunction.moebius_apply_prime hq]
  have hlog : Real.log (p*q : ℕ) = Real.log (p : ℝ) + Real.log (q : ℝ) := by
    rw [Nat.cast_mul]
    exact Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hq.ne_zero)
  simp only [h1, hmp, hmq, hm, detectorCoefficient, ite_eq_right (not_lt.mpr hpLow),
    ite_eq_right (not_lt.mpr hqLow), ite_eq_left hmid, Nat.cast_one, Real.log_one, sub_zero,
    ite_self, hlog]
  ring

/-- The three-prime row after collecting its logarithms. -/
theorem transferred_three_factor_weight (logN logp logq : ℝ) :
    logN - (logN - logp) - (logN - logq) + logN = logp + logq := by ring

theorem balanced_source_charge {H B logN : ℝ} (hh : H = -logN) (hb : B = 2 * logN) :
    H + B = B / 2 := by linarith

end GoldbachChowla.YWindow
