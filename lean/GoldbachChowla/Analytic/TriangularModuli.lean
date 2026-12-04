import GoldbachChowla.Analytic.CommonGcdArithmetic
import GoldbachChowla.Analytic.SquareExpansion
import Mathlib.Tactic

/-! Finite multiplicity control for the moduli lcm(b^2,d). The actual
triangular lower endpoint remains attached to d in the tail operator. -/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace GoldbachChowla

theorem common_lcm_squareRootDivisors (b d : ℕ) (hb : 0 < b) (hd : Squarefree d) :
    ((b ^ 2).lcm d).divisors.filter (fun r => r ^ 2 ∣ (b ^ 2).lcm d) = b.divisors := by
  obtain ⟨hr, hu, hmul⟩ := common_gcd_decomposition b d hb hd
  have hq : (b ^ 2).lcm d = b ^ 2 * (d / b.gcd d) := by
    simpa only [hmul] using common_lcm_square_cofactor b (b.gcd d) (d / b.gcd d) hr hu
  have hsf : Squarefree (d / b.gcd d) :=
    Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right b d)) hd
  rw [hq]
  exact squareRootDivisors_sq_mul_squarefree (d / b.gcd d) b hsf hb.ne'

theorem common_lcm_square_left_unique (b₁ d₁ b₂ d₂ : ℕ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hd₁ : Squarefree d₁) (hd₂ : Squarefree d₂)
    (hq : (b₁ ^ 2).lcm d₁ = (b₂ ^ 2).lcm d₂) : b₁ = b₂ := by
  have hs₁ := common_lcm_squareRootDivisors b₁ d₁ hb₁ hd₁
  have hs₂ := common_lcm_squareRootDivisors b₂ d₂ hb₂ hd₂
  rw [hq] at hs₁
  have hdivisors : b₁.divisors = b₂.divisors := hs₁.symm.trans hs₂
  apply Nat.dvd_antisymm
  · apply Nat.dvd_of_mem_divisors
    rw [← hdivisors]
    exact Nat.mem_divisors.mpr ⟨dvd_refl _, hb₁.ne'⟩
  · apply Nat.dvd_of_mem_divisors
    rw [hdivisors]
    exact Nat.mem_divisors.mpr ⟨dvd_refl _, hb₂.ne'⟩

def triangularModulusPairs (B D q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 B).product (Finset.Icc 1 D)).filter
    (fun bd => Squarefree bd.2 ∧ (bd.1 ^ 2).lcm bd.2 = q)

theorem triangularModulusPairs_card_le (B D q : ℕ) :
    (triangularModulusPairs B D q).card ≤ q.divisors.card := by
  apply Finset.card_le_card_of_injOn (fun bd : ℕ × ℕ => bd.2)
  · intro bd hbd
    obtain ⟨hbox, hsf, hq⟩ := Finset.mem_filter.mp hbd
    obtain ⟨hb, hd⟩ := Finset.mem_product.mp hbox
    have hbpos : 0 < bd.1 := (Finset.mem_Icc.mp hb).1
    have hqne : q ≠ 0 := by
      rw [← hq]
      exact Nat.lcm_ne_zero (pow_ne_zero 2 hbpos.ne') hsf.ne_zero
    exact Nat.mem_divisors.mpr ⟨hq ▸ Nat.dvd_lcm_right (bd.1 ^ 2) bd.2, hqne⟩
  · intro bd₁ h₁ bd₂ h₂ hsnd
    obtain ⟨hbox₁, hsf₁, hq₁⟩ := Finset.mem_filter.mp h₁
    obtain ⟨hbox₂, hsf₂, hq₂⟩ := Finset.mem_filter.mp h₂
    have hb₁ := (Finset.mem_Icc.mp (Finset.mem_product.mp hbox₁).1).1
    have hb₂ := (Finset.mem_Icc.mp (Finset.mem_product.mp hbox₂).1).1
    have hfst := common_lcm_square_left_unique bd₁.1 bd₁.2 bd₂.1 bd₂.2
      hb₁ hb₂ hsf₁ hsf₂ (hq₁.trans hq₂.symm)
    exact Prod.ext hfst hsnd

theorem triangularModulusPairs_modulus_le (B D q b d : ℕ)
    (hbd : (b, d) ∈ triangularModulusPairs B D q) : q ≤ B ^ 2 * D := by
  obtain ⟨hbox, _, hq⟩ := Finset.mem_filter.mp hbd
  obtain ⟨hb, hd⟩ := Finset.mem_product.mp hbox
  rw [← hq]
  exact (Nat.lcm_le_mul (pow_pos (Finset.mem_Icc.mp hb).1 2) (Finset.mem_Icc.mp hd).1).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_left (Finset.mem_Icc.mp hb).2 2) (Finset.mem_Icc.mp hd).2)

end GoldbachChowla
