import Fractional.PrimeReciprocal

/-! The same prime-kernel sum pays the outer summation of the explicit
sieve remainders. No additional prime distribution input is needed. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.PublicSupplement.Fractional

def reciprocalMarkMassFrom (a : ℝ) (N : ℕ) : ℝ :=
  ∑ p∈GoldbachChowla.PrimeHarmonic.primeHarmonicBox N
      (fun _ : Fin 2 => a) (fun _ => tightLamR),
    hingeWeight tightLamR (primeLogPoint N p).1*
      hingeWeight tightLamR (primeLogPoint N p).2/((p 0 : ℝ)*(p 1 : ℝ))

theorem reciprocalMarkMassFrom_nonneg (a : ℝ) (N : ℕ) :
    0≤reciprocalMarkMassFrom a N := by
  unfold reciprocalMarkMassFrom
  apply Finset.sum_nonneg
  intro p hp
  have hlam : (1 : ℝ)/3<tightLamR := by norm_num [tightLamR,tightCutoffQ]
  exact div_nonneg (mul_nonneg (hingeWeight_nonneg hlam) (hingeWeight_nonneg hlam))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem reciprocalMarkMassFrom_le_kernel {a : ℝ} (ha : 0<a) {N : ℕ}
    (hN : (1 : ℝ)<N) :
    16*reciprocalMarkMassFrom a N≤reciprocalPrimeKernelSumFrom a N := by
  unfold reciprocalMarkMassFrom reciprocalPrimeKernelSumFrom
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have h := (GoldbachChowla.PrimeHarmonic.mem_primeHarmonicBox_iff hN).1 hp
  let x := (primeLogPoint N p).1
  let y := (primeLogPoint N p).2
  have hx : 0<x := ha.trans (h 0).2.1
  have hy : 0<y := ha.trans (h 1).2.1
  have hxl : x≤tightLamR := (h 0).2.2
  have hyl : y≤tightLamR := (h 1).2.2
  have hlam : (1 : ℝ)/3<tightLamR := by norm_num [tightLamR,tightCutoffQ]
  have hlamTwo : 2*tightLamR<1 := by norm_num [tightLamR,tightCutoffQ]
  have hs : 0<1-x-y := by linarith
  have hs1 : (1-x-y)^2≤1 := by nlinarith
  have hPQ : 0<(p 0 : ℝ)*(p 1 : ℝ) := mul_pos
    (by exact_mod_cast (h 0).1.pos) (by exact_mod_cast (h 1).1.pos)
  have hnum : 0≤16*hingeWeight tightLamR x*hingeWeight tightLamR y :=
    mul_nonneg (mul_nonneg (by norm_num) (hingeWeight_nonneg hlam)) (hingeWeight_nonneg hlam)
  have hden := mul_le_mul_of_nonneg_left hs1 hPQ.le
  rw [mul_one] at hden
  have hh := div_le_div_of_nonneg_left hnum
    (mul_pos hPQ (sq_pos_of_pos hs)) hden
  change 16*(hingeWeight tightLamR x*hingeWeight tightLamR y/
    ((p 0 : ℝ)*(p 1 : ℝ)))≤_
  convert hh using 1 <;> ring

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.reciprocalMarkMassFrom_le_kernel
