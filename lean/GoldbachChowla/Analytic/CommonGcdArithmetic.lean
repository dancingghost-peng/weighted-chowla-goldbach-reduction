import GoldbachChowla.Analytic.TotientCoefficients

/-! Finite gcd/cofactor arithmetic for the retained common coefficients.
The cofactor retains the coprimality mask needed by the ordinary GY sums. -/

set_option autoImplicit false
noncomputable section

namespace GoldbachChowla

theorem common_gcd_mul (b r u : ℕ) (hr : r ∣ b) (hu : u.Coprime b) :
    b.gcd (r * u) = r := by
  rw [Nat.gcd_comm, Nat.mul_comm r u]
  exact Nat.gcd_mul_of_coprime_of_dvd hu hr

theorem common_lcm_square_cofactor (b r u : ℕ) (hr : r ∣ b) (hu : u.Coprime b) :
    (b ^ 2).lcm (r * u) = b ^ 2 * u := by
  have hpow : (b ^ 2).Coprime u := hu.symm.pow_left 2
  apply Nat.dvd_antisymm
  · apply Nat.lcm_dvd
    · exact dvd_mul_right _ _
    · exact Nat.mul_dvd_mul (hr.trans (dvd_pow_self b (by decide : 2 ≠ 0))) (dvd_refl u)
  · exact hpow.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_left _ _)
      ((dvd_mul_left u r).trans (Nat.dvd_lcm_right _ _))

theorem common_totient_lcm_cofactor (b r u : ℕ) (hr : r ∣ b) (hu : u.Coprime b) :
    Nat.totient ((b ^ 2).lcm (r * u)) =
      b * Nat.totient b * Nat.totient u := by
  rw [common_lcm_square_cofactor b r u hr hu,
    Nat.totient_mul (hu.symm.pow_left 2), totient_square]

theorem common_muR_cofactor (b r u : ℕ) (hr : r ∣ b) (hu : u.Coprime b) :
    muR (r * u) = muR r * muR u := by
  have hru : r.Coprime u := Nat.Coprime.of_dvd_left hr hu.symm
  unfold muR
  rw [moebius_product, if_pos hru]
  push_cast
  rfl

theorem common_gcd_decomposition (b d : ℕ) (hb : 0 < b) (hd : Squarefree d) :
    b.gcd d ∣ b ∧ (d / b.gcd d).Coprime b ∧ b.gcd d * (d / b.gcd d) = d := by
  refine ⟨Nat.gcd_dvd_left _ _, ?_, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)⟩
  simpa only [Nat.gcd_comm] using Nat.coprime_div_gcd_of_squarefree hd hb.ne'

end GoldbachChowla
