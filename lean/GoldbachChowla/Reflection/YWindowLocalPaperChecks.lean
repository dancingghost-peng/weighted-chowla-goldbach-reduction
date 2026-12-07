import GoldbachChowla.Reflection.YWindowFinite

/-! Finite checks for the two local balanced-source proof notes. The input
propositions for the normalized signed sieve pieces are stated explicitly. -/

set_option autoImplicit false
noncomputable section

namespace GoldbachChowla.YWindow

/-- The roughness-difference identity from the proof retaining the true
partner prime. Integer upper and lower cutoffs express the strict guards. -/
theorem rough_band_iff_two_primes {v lo hi : ℕ}
    (hlo : 1 < lo) (horder : lo ≤ hi) (hlength : hi^2 < v) (hshort : v < lo^3) :
    (lo ≤ v.minFac ∧ v.minFac < hi) ↔
      ∃ q P : ℕ, q.Prime ∧ P.Prime ∧ lo ≤ q ∧ q < hi ∧ q < P ∧ v = q*P := by
  have hv : 1 < v := by
    have hh : 1 ≤ hi^2 := by nlinarith [show 1 ≤ hi by omega]
    omega
  let q := v.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega : v ≠ 1)
  constructor
  · intro ⟨hla, hub⟩
    change lo ≤ q at hla
    change q < hi at hub
    obtain ⟨P, hvP⟩ := Nat.minFac_dvd v
    change v = q * P at hvP
    have hP : hi < P := by
      by_contra! h
      have hle := Nat.mul_le_mul hub.le h
      nlinarith only [hle, hvP, hlength]
    have hPprime : P.Prime := by
      by_contra hcomposite
      let t := P.minFac
      have ht : t.Prime := Nat.minFac_prime (by omega : P ≠ 1)
      have htd : t ∣ P := Nat.minFac_dvd P
      have htv : t ∣ v := by
        rw [hvP]
        exact htd.trans (dvd_mul_left P q)
      have hqt : q ≤ t := Nat.minFac_le_of_dvd ht.two_le htv
      obtain ⟨k, hPk⟩ := htd
      have htk : t ≤ k := by
        have hh := Nat.minFac_le_div (by omega : 0 < P) hcomposite
        change t ≤ P / t at hh
        rwa [hPk, Nat.mul_div_cancel_left _ ht.pos] at hh
      have hlow : lo^3 ≤ q * (t*k) := by
        rw [pow_succ, pow_succ, pow_one, Nat.mul_assoc]
        exact Nat.mul_le_mul hla (Nat.mul_le_mul (hla.trans hqt) (hla.trans (hqt.trans htk)))
      rw [hvP, hPk] at hshort
      omega
    exact ⟨q, P, hq, hPprime, hla, hub, hub.trans hP, hvP⟩
  · rintro ⟨a, b, ha, hb, hla, hah, hab, rfl⟩
    have hdiv : (a*b).minFac ∣ a*b := Nat.minFac_dvd _
    have hprim : ((a*b).minFac).Prime := Nat.minFac_prime (by nlinarith [ha.two_le, hb.two_le])
    have heq : (a*b).minFac = a := by
      have hmin := Nat.minFac_le_of_dvd ha.two_le (dvd_mul_right a b)
      rcases hprim.dvd_mul.mp hdiv with ha' | hb'
      · exact ((Nat.dvd_prime ha).mp ha').resolve_left hprim.ne_one
      · have hh := ((Nat.dvd_prime hb).mp hb').resolve_left hprim.ne_one
        omega
    exact ⟨heq.symm ▸ hla, heq.symm ▸ hah⟩

/-- Endpoint arithmetic for the [.319,.321] balanced-source payment.
The Selberg upper bound that supplies this expression is a paper input. -/
theorem balanced_strip_scalar_price :
    (1579972 : ℝ) / 10^11 *
      ((321 - 319) / 1000 / ((319 / 1000) * (1 / 4 - 321 / 2000 - 1 / 10^6))) <
    111 / 10^8 := by norm_num

/-- The six assignments of two large prime moduli to the three slots of
the quoted projection, allowing both primes in one slot. -/
theorem two_large_slots_incompatible
    (s q1 q2 q3 : ℝ) (hs : 0 ≤ s) (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3)
    (hfirst : q1 < s) (hsecond : 2*s+q2+2*q3 < 1)
    (hthird : s+q1+5*q2+2*q3 < 2)
    (hslots :
      636/1000 ≤ q1 ∨ 636/1000 ≤ q2 ∨ 636/1000 ≤ q3 ∨
      (318/1000 ≤ q1 ∧ 318/1000 ≤ q2) ∨
      (318/1000 ≤ q1 ∧ 318/1000 ≤ q3) ∨
      (318/1000 ≤ q2 ∧ 318/1000 ≤ q3)) : False := by
  rcases hslots with h | h | h | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> linarith

/-- The upper sign for the first three marked layers, given the normalized
linear-sieve inequalities of the local paper. -/
theorem marked_zero_through_two
    (e0 e1 e2 eps J2 : ℝ)
    (heps : eps ≤ 1273/10^6) (heps0 : 0 ≤ eps)
    (h2cap : J2 ≤ 823/1000)
    (he0 : e0 ≤ -1 + 2*eps) (he1 : e1 ≤ 0)
    (he2 : e2 ≤ (1+eps)*J2) :
    e0 + e1 + e2 < -17/100 := by
  have hh := mul_le_mul_of_nonneg_left h2cap (by linarith : 0 ≤ 1+eps)
  nlinarith only [hh, heps, he0, he1, he2]

/-- The reversed lower sign when the fourth displayed layer is included.
Here A stands for twice J30 plus J31. The identity for the integrals and
all sieve errors remain the explicit bounds supplied by the paper. -/
theorem marked_zero_through_three
    (v J2 A J33 : ℝ) (h2 : 822/1000 ≤ J2)
    (h33 : J33 ≤ 3/2) (hrel : 2/5 ≤ A - J33)
    (hv : -(1+1273/10^6)*(1+J33+1/47500) +
      (1-1273/10^6)*((1-2/47500)*J2+(1-3/47500)*A) ≤ v) :
    21/100 < v := by
  linarith only [h2, h33, hrel, hv]

end GoldbachChowla.YWindow
