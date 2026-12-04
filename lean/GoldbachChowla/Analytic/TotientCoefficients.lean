import GoldbachChowla.Basic.Arithmetic
import Mathlib.Data.Nat.Squarefree

/-! Finite arithmetic underlying the common coefficients in the triangular
tail. No partial-sum estimate or Euler-product asymptotic is asserted. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

private def totientArithmetic : ArithmeticFunction ℕ := ⟨Nat.totient, by simp⟩

private theorem totientArithmetic_multiplicative : totientArithmetic.IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · change Nat.totient 1 = 1
    exact Nat.totient_one
  · intro m n hmn
    exact Nat.totient_mul hmn

theorem totient_square (b : ℕ) : Nat.totient (b^2) = b * Nat.totient b := by
  by_cases hb : b = 0
  · simp [hb]
  · have hp : 0 < Nat.totient b := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hb)
    apply Nat.eq_of_mul_eq_mul_left hp
    simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using
      Nat.totient_gcd_mul_totient_mul b b

theorem gcd_square_of_squarefree_right (b d : ℕ) (hd : Squarefree d) :
    (b^2).gcd d = b.gcd d := by
  apply Nat.dvd_antisymm
  · have hg : Squarefree ((b^2).gcd d) :=
      Squarefree.squarefree_of_dvd (Nat.gcd_dvd_right (b^2) d) hd
    apply Nat.dvd_gcd
    · exact (hg.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp (Nat.gcd_dvd_left (b^2) d)
    · exact Nat.gcd_dvd_right (b^2) d
  · apply Nat.dvd_gcd
    · exact (Nat.gcd_dvd_left b d).trans (dvd_pow_self b (by decide : 2 ≠ 0))
    · exact Nat.gcd_dvd_right b d

theorem totient_lcm_square_mul_gcd (b d : ℕ) (hd : Squarefree d) :
    Nat.totient ((b^2).lcm d) * Nat.totient (b.gcd d) =
      b * Nat.totient b * Nat.totient d := by
  have h := totientArithmetic_multiplicative.lcm_apply_mul_gcd_apply
    (x := b^2) (y := d)
  change Nat.totient ((b^2).lcm d) * Nat.totient ((b^2).gcd d) =
    Nat.totient (b^2) * Nat.totient d at h
  rwa [gcd_square_of_squarefree_right b d hd, totient_square] at h

theorem totient_lcm_square_real (b d : ℕ) (hb : 0 < b) (hd : Squarefree d) :
    (Nat.totient ((b^2).lcm d) : ℝ) =
      (b : ℝ) * Nat.totient b * Nat.totient d / Nat.totient (b.gcd d) := by
  have hg : 0 < b.gcd d := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (Nat.ne_of_gt hb))
  have hphi : (Nat.totient (b.gcd d) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.totient_pos.mpr hg))
  apply (eq_div_iff hphi).mpr
  exact_mod_cast totient_lcm_square_mul_gcd b d hd

def commonCoefficient (N B d : ℕ) : ℝ :=
  muR d * ∑ b ∈ (Finset.Icc 1 B).filter (fun b => (b*d).Coprime N),
    muR b / (Nat.totient ((b^2).lcm d) : ℝ)

def commonPartialMass (N B y : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 y, commonCoefficient N B d

def commonPartialLog (N B y : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 y, commonCoefficient N B d * (-Real.log d)

theorem commonCoefficient_zero_of_not_coprime (N B d : ℕ) (hd : ¬ d.Coprime N) :
    commonCoefficient N B d = 0 := by
  have hfilter : (Finset.Icc 1 B).filter (fun b => (b*d).Coprime N) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    obtain ⟨_, hcop⟩ := Finset.mem_filter.mp hb
    exact hd ((Nat.coprime_mul_iff_left.mp hcop).2)
  simp [commonCoefficient, hfilter]

theorem commonCoefficient_zero_of_not_squarefree (N B d : ℕ) (hd : ¬ Squarefree d) :
    commonCoefficient N B d = 0 := by
  have hmu : muR d = 0 := by
    unfold muR
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd]
    norm_num
  simp [commonCoefficient, hmu]

theorem commonCoefficient_coprime (N B d : ℕ) (hd : d.Coprime N) :
    commonCoefficient N B d = muR d *
      ∑ b ∈ (Finset.Icc 1 B).filter (fun b => b.Coprime N),
        muR b / (Nat.totient ((b^2).lcm d) : ℝ) := by
  have hfilter : (Finset.Icc 1 B).filter (fun b => (b*d).Coprime N) =
      (Finset.Icc 1 B).filter (fun b => b.Coprime N) := by
    ext b
    simp only [Finset.mem_filter, Nat.coprime_mul_iff_left]
    constructor
    · rintro ⟨hr, hb, _⟩
      exact ⟨hr, hb⟩
    · rintro ⟨hr, hb⟩
      exact ⟨hr, hb, hd⟩
  unfold commonCoefficient
  rw [hfilter]

end GoldbachChowla
