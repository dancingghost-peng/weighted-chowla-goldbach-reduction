import Mathlib.Tactic

/-! Pointwise chord bounds for the actual rational integration kernel.
No asymptotic sieve or arithmetic counting statement is assumed here. -/
set_option autoImplicit false
noncomputable section

namespace GoldbachChowla.PublicSupplement.Fractional

def chord (u v fu fv x : ℝ) : ℝ :=
  ((v-x)*fu+(x-u)*fv)/(v-u)

theorem chord_add (u v a b c d x : ℝ) :
    chord u v (a+c) (b+d) x = chord u v a b x + chord u v c d x := by
  dsimp [chord]
  ring

theorem chord_mul (u v a b c x : ℝ) :
    chord u v (c*a) (c*b) x = c*chord u v a b x := by
  dsimp [chord]
  ring

theorem chord_mono {u v x a b c d : ℝ} (huv : u<v) (hux : u≤x) (hxv : x≤v)
    (hac : a≤c) (hbd : b≤d) : chord u v a b x ≤ chord u v c d x := by
  unfold chord
  exact div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hac (sub_nonneg.mpr hxv))
      (mul_le_mul_of_nonneg_left hbd (sub_nonneg.mpr hux))) (sub_pos.mpr huv).le

theorem inverse_chord {u v x : ℝ} (hu : 0<u) (huv : u<v) (hux : u≤x) (hxv : x≤v) :
    1/x ≤ chord u v (1/u) (1/v) x := by
  have hv : 0<v := hu.trans huv
  have hx : 0<x := hu.trans_le hux
  have hid : chord u v (1/u) (1/v) x - 1/x =
      (x-u)*(v-x)/(u*v*x) := by
    dsimp [chord]
    field_simp [hu.ne',hv.ne',hx.ne',sub_ne_zero.mpr huv.ne']
    <;> ring
  apply sub_nonneg.mp
  rw [hid]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hux) (sub_nonneg.mpr hxv))
    (by positivity)

theorem inverse_square_chord {u v x : ℝ} (hu : 0<u) (huv : u<v)
    (hux : u≤x) (hxv : x≤v) :
    1/x^2 ≤ chord u v (1/u^2) (1/v^2) x := by
  have hv : 0<v := hu.trans huv
  have hx : 0<x := hu.trans_le hux
  have hid : chord u v (1/u^2) (1/v^2) x - 1/x^2 =
      (x-u)*(v-x)*((u+v)*x+u*v)/(u^2*v^2*x^2) := by
    dsimp [chord]
    field_simp [hu.ne',hv.ne',hx.ne',sub_ne_zero.mpr huv.ne']
    <;> ring
  apply sub_nonneg.mp
  rw [hid]
  exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hux) (sub_nonneg.mpr hxv))
    (by positivity)) (by positivity)

theorem reflected_inverse_chord {c u v x : ℝ} (huv : u<v) (hvc : v<c)
    (hux : u≤x) (hxv : x≤v) :
    1/(c-x) ≤ chord u v (1/(c-u)) (1/(c-v)) x := by
  have h := inverse_chord (sub_pos.mpr hvc) (show c-v<c-u by linarith)
    (show c-v≤c-x by linarith) (show c-x≤c-u by linarith)
  have heq : chord (c-v) (c-u) (1/(c-v)) (1/(c-u)) (c-x) =
      chord u v (1/(c-u)) (1/(c-v)) x := by
    unfold chord
    rw [show (c-u)-(c-v)=v-u by ring,
      show (c-u)-(c-x)=x-u by ring,
      show (c-x)-(c-v)=v-x by ring]
    ring
  simpa only [heq] using h

theorem reflected_inverse_square_chord {c u v x : ℝ} (huv : u<v) (hvc : v<c)
    (hux : u≤x) (hxv : x≤v) :
    1/(c-x)^2 ≤ chord u v (1/(c-u)^2) (1/(c-v)^2) x := by
  have h := inverse_square_chord (sub_pos.mpr hvc) (show c-v<c-u by linarith)
    (show c-v≤c-x by linarith) (show c-x≤c-u by linarith)
  have heq : chord (c-v) (c-u) (1/(c-v)^2) (1/(c-u)^2) (c-x) =
      chord u v (1/(c-u)^2) (1/(c-v)^2) x := by
    unfold chord
    rw [show (c-u)-(c-v)=v-u by ring,
      show (c-u)-(c-x)=x-u by ring,
      show (c-x)-(c-v)=v-x by ring]
    ring
  simpa only [heq] using h

def kernelGeneral (b c x : ℝ) : ℝ := 1/(b*x*(c-x)^2)

theorem kernel_partial_fractions {b c x : ℝ} (hb : b≠0) (hc : c≠0)
    (hx : x≠0) (hcx : c-x≠0) :
    kernelGeneral b c x = (1/(b*c^2))*(1/x) +
       (1/(b*c^2))*(1/(c-x))+(1/(b*c))*(1/(c-x)^2) := by
  unfold kernelGeneral
  field_simp
  <;> ring

theorem kernelGeneral_chord {b c u v x : ℝ} (hb : 0<b) (hu : 0<u)
    (huv : u<v) (hvc : v<c) (hux : u≤x) (hxv : x≤v) :
    kernelGeneral b c x ≤ chord u v (kernelGeneral b c u) (kernelGeneral b c v) x := by
  have hv : 0<v := hu.trans huv
  have hc : 0<c := hv.trans hvc
  have hx : 0<x := hu.trans_le hux
  have hcx : 0<c-x := by linarith
  have hcu : 0<c-u := by linarith
  have hcv : 0<c-v := sub_pos.mpr hvc
  have h1 := mul_le_mul_of_nonneg_left (inverse_chord hu huv hux hxv)
    (show 0≤1/(b*c^2) by positivity)
  have h2 := mul_le_mul_of_nonneg_left (reflected_inverse_chord huv hvc hux hxv)
    (show 0≤1/(b*c^2) by positivity)
  have h3 := mul_le_mul_of_nonneg_left (reflected_inverse_square_chord huv hvc hux hxv)
    (show 0≤1/(b*c) by positivity)
  rw [kernel_partial_fractions hb.ne' hc.ne' hx.ne' hcx.ne',
      kernel_partial_fractions hb.ne' hc.ne' hu.ne' hcu.ne',
      kernel_partial_fractions hb.ne' hc.ne' hv.ne' hcv.ne']
  rw [chord_add,chord_add,chord_mul,chord_mul,chord_mul]
  exact add_le_add (add_le_add h1 h2) h3

def kernel (a b : ℝ) : ℝ := 1/(a*b*(1-a-b)^2)

theorem kernel_symm (a b : ℝ) : kernel a b = kernel b a := by
  unfold kernel
  congr 1
  ring

theorem kernel_chord_first {b u v x : ℝ} (hb : 0<b) (hu : 0<u)
    (huv : u<v) (hvb : v+b<1) (hux : u≤x) (hxv : x≤v) :
    kernel x b ≤ chord u v (kernel u b) (kernel v b) x := by
  have h := kernelGeneral_chord hb hu huv (show v<1-b by linarith) hux hxv
  convert h using 1 <;> unfold kernel kernelGeneral <;> congr 1 <;> ring

theorem kernel_chord_second {a u v y : ℝ} (ha : 0<a) (hu : 0<u)
    (huv : u<v) (hva : a+v<1) (huy : u≤y) (hyv : y≤v) :
    kernel a y ≤ chord u v (kernel a u) (kernel a v) y := by
  rw [kernel_symm a y,kernel_symm a u,kernel_symm a v]
  exact kernel_chord_first ha hu huv (by linarith) huy hyv

theorem kernel_rectangle_chord {a0 a1 b0 b1 x y : ℝ}
    (ha0 : 0<a0) (hb0 : 0<b0) (haa : a0<a1) (hbb : b0<b1)
    (hab : a1+b1<1) (hax : a0≤x) (hxa : x≤a1) (hby : b0≤y) (hyb : y≤b1) :
    kernel x y ≤ chord a0 a1
      (chord b0 b1 (kernel a0 b0) (kernel a0 b1) y)
      (chord b0 b1 (kernel a1 b0) (kernel a1 b1) y) x := by
  have hy : 0<y := hb0.trans_le hby
  apply (kernel_chord_first hy ha0 haa (by linarith) hax hxa).trans
  apply chord_mono haa hax hxa
  · exact kernel_chord_second ha0 hb0 hbb (by linarith) hby hyb
  · exact kernel_chord_second (ha0.trans haa) hb0 hbb hab hby hyb

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.kernel_rectangle_chord
