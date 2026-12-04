import Fractional.Kernel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exact integration of the nonnegative weighted chord majorants.
This module proves quadrature identities, not the arithmetic sieve estimate. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Interval

namespace GoldbachChowla.PublicSupplement.Fractional

def affineWeight (lam d x : ℝ) : ℝ := (lam-x)/d

def leftMass (lam d u v : ℝ) : ℝ :=
  (v-u)*(2*affineWeight lam d u+affineWeight lam d v)/6

def rightMass (lam d u v : ℝ) : ℝ :=
  (v-u)*(affineWeight lam d u+2*affineWeight lam d v)/6

def chordPrimitive (lam d u v A B x : ℝ) : ℝ :=
  ((A-B)*x^3/3+(lam*(B-A)-A*v+B*u)*x^2/2+lam*(A*v-B*u)*x)/(d*(v-u))

theorem chordPrimitive_deriv (lam d u v A B x : ℝ) :
    HasDerivAt (chordPrimitive lam d u v A B)
      (affineWeight lam d x*chord u v A B x) x := by
  have h3 := (((hasDerivAt_id x).pow 3).const_mul (A-B)).div_const 3
  have h2 := (((hasDerivAt_id x).pow 2).const_mul (lam*(B-A)-A*v+B*u)).div_const 2
  have h1 := (hasDerivAt_id x).const_mul (lam*(A*v-B*u))
  convert ((h3.add h2).add h1).div_const (d*(v-u)) using 1
  · funext y
    rfl
  · dsimp [affineWeight,chord]
    norm_num only [Pi.pow_apply,id_eq,pow_one,mul_one]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

theorem weighted_chord_integral {lam d u v A B : ℝ} (hd : d≠0) (huv : u<v) :
    (∫ x in u..v, affineWeight lam d x*chord u v A B x) =
      leftMass lam d u v*A+rightMass lam d u v*B := by
  have hc : Continuous (fun x : ℝ => affineWeight lam d x*chord u v A B x) := by
    unfold affineWeight chord
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => chordPrimitive_deriv lam d u v A B x) (hc.intervalIntegrable u v)]
  unfold chordPrimitive leftMass rightMass affineWeight
  field_simp [hd,sub_ne_zero.mpr huv.ne']
  <;> ring

theorem chord_commute (u v r s A B C D x y : ℝ) :
    chord u v (chord r s A C y) (chord r s B D y) x =
      chord r s (chord u v A B x) (chord u v C D x) y := by
  unfold chord
  ring

theorem integral_weighted_rectangle_chord {lam d u v r s A B C D : ℝ}
    (hd : d≠0) (huv : u<v) (hrs : r<s) :
    (∫ x in u..v, ∫ y in r..s,
       affineWeight lam d x*affineWeight lam d y*
         chord u v (chord r s A C y) (chord r s B D y) x) =
      leftMass lam d u v*leftMass lam d r s*A+
      leftMass lam d u v*rightMass lam d r s*C+
      rightMass lam d u v*leftMass lam d r s*B+
      rightMass lam d u v*rightMass lam d r s*D := by
  have hin : ∀ x : ℝ,
      (∫ y in r..s, affineWeight lam d x*affineWeight lam d y*
       chord u v (chord r s A C y) (chord r s B D y) x) =
       affineWeight lam d x*
       chord u v (leftMass lam d r s*A+rightMass lam d r s*C)
                   (leftMass lam d r s*B+rightMass lam d r s*D) x := by
    intro x
    have heq : (fun y : ℝ => affineWeight lam d x*affineWeight lam d y*
        chord u v (chord r s A C y) (chord r s B D y) x) =
        (fun y : ℝ => affineWeight lam d x*(affineWeight lam d y*
          chord r s (chord u v A B x) (chord u v C D x) y)) := by
      funext y
      rw [chord_commute]
      ring
    rw [heq,intervalIntegral.integral_const_mul,weighted_chord_integral hd hrs]
    congr 1
    rw [chord_add,chord_mul,chord_mul]
  simp_rw [hin]
  rw [weighted_chord_integral hd huv]
  ring

theorem affineWeight_nonneg {lam d x : ℝ} (hd : 0<d) (hx : x≤lam) :
    0≤affineWeight lam d x := div_nonneg (sub_nonneg.mpr hx) hd.le

theorem kernel_weighted_rectangle_chord {lam d u v r s x y : ℝ}
    (hd : 0<d) (hu : 0<u) (hr : 0<r) (huv : u<v) (hrs : r<s)
    (hvs : v+s<1) (hvlam : v≤lam) (hslam : s≤lam)
    (hux : u≤x) (hxv : x≤v) (hry : r≤y) (hys : y≤s) :
    affineWeight lam d x*affineWeight lam d y*kernel x y ≤
      affineWeight lam d x*affineWeight lam d y*
       chord u v (chord r s (kernel u r) (kernel u s) y)
                 (chord r s (kernel v r) (kernel v s) y) x := by
  apply mul_le_mul_of_nonneg_left
    (kernel_rectangle_chord hu hr huv hrs hvs hux hxv hry hys)
  exact mul_nonneg (affineWeight_nonneg hd (hxv.trans hvlam))
    (affineWeight_nonneg hd (hys.trans hslam))

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.integral_weighted_rectangle_chord
