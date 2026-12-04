import Fractional.ChordIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Integration of the actual kernel, with regularity proved on the entire
rectangle. No integrability or convexity hypothesis is left to the caller. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Interval

namespace GoldbachChowla.PublicSupplement.Fractional

def clipInterval (u v x : ℝ) : ℝ := max u (min v x)

theorem clipInterval_mem {u v : ℝ} (huv : u≤v) (x : ℝ) :
    clipInterval u v x ∈ Set.Icc u v := by
  constructor
  · exact le_max_left _ _
  · exact max_le huv (min_le_left _ _)

theorem clipInterval_eq {u v x : ℝ} (hx : x∈Set.Icc u v) :
    clipInterval u v x=x := by
  simp [clipInterval,min_eq_right hx.2,max_eq_right hx.1]

theorem continuous_clipInterval (u v : ℝ) : Continuous (clipInterval u v) := by
  unfold clipInterval
  fun_prop

def weightedKernel (lam d x y : ℝ) : ℝ :=
  affineWeight lam d x*affineWeight lam d y*kernel x y

def clippedWeightedKernel (lam d u v r s x y : ℝ) : ℝ :=
  affineWeight lam d x*affineWeight lam d y*
    kernel (clipInterval u v x) (clipInterval r s y)

theorem clippedWeightedKernel_eq {lam d u v r s x y : ℝ}
    (hx : x∈Set.Icc u v) (hy : y∈Set.Icc r s) :
    clippedWeightedKernel lam d u v r s x y=weightedKernel lam d x y := by
  simp only [clippedWeightedKernel,weightedKernel,clipInterval_eq hx,clipInterval_eq hy]

theorem continuous_clippedWeightedKernel {lam d u v r s : ℝ}
    (hu : 0<u) (hr : 0<r) (huv : u≤v) (hrs : r≤s) (hvs : v+s<1) :
    Continuous (Function.uncurry (clippedWeightedKernel lam d u v r s)) := by
  have hc1 : Continuous (fun z : ℝ×ℝ => clipInterval u v z.1) :=
    (continuous_clipInterval u v).comp continuous_fst
  have hc2 : Continuous (fun z : ℝ×ℝ => clipInterval r s z.2) :=
    (continuous_clipInterval r s).comp continuous_snd
  have hden : ∀ z : ℝ×ℝ,
      clipInterval u v z.1*clipInterval r s z.2*
        (1-clipInterval u v z.1-clipInterval r s z.2)^2≠0 := by
    intro z
    have hx := clipInterval_mem huv z.1
    have hy := clipInterval_mem hrs z.2
    have hpos : 0<1-clipInterval u v z.1-clipInterval r s z.2 := by
      linarith only [hx.2,hy.2,hvs]
    exact ne_of_gt (mul_pos (mul_pos (hu.trans_le hx.1) (hr.trans_le hy.1))
      (sq_pos_of_pos hpos))
  have hk : Continuous (fun z : ℝ×ℝ =>
      1/(clipInterval u v z.1*clipInterval r s z.2*
        (1-clipInterval u v z.1-clipInterval r s z.2)^2)) :=
    continuous_const.div ((hc1.mul hc2).mul (((continuous_const.sub hc1).sub hc2).pow 2)) hden
  unfold Function.uncurry clippedWeightedKernel kernel affineWeight
  exact (((continuous_const.sub continuous_fst).div_const d).mul
    ((continuous_const.sub continuous_snd).div_const d)).mul hk

theorem weightedKernel_inner_integrable {lam d u v r s x : ℝ}
    (hu : 0<u) (hr : 0<r) (huv : u≤v) (hrs : r≤s) (hvs : v+s<1)
    (hx : x∈Set.Icc u v) :
    IntervalIntegrable (weightedKernel lam d x) volume r s := by
  have hc := continuous_clippedWeightedKernel (lam:=lam) (d:=d) hu hr huv hrs hvs
  have hc' : Continuous (clippedWeightedKernel lam d u v r s x) :=
    hc.comp (continuous_const.prodMk continuous_id)
  apply ContinuousOn.intervalIntegrable_of_Icc hrs
  apply hc'.continuousOn.congr
  intro y hy
  exact (clippedWeightedKernel_eq hx hy).symm

theorem weightedKernel_inner_integral_eq_clipped {lam d u v r s x : ℝ}
    (hrs : r≤s) (hx : x∈Set.Icc u v) :
    (∫ y in r..s, weightedKernel lam d x y)=
      (∫ y in r..s, clippedWeightedKernel lam d u v r s x y) := by
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le hrs] at hy
  exact (clippedWeightedKernel_eq hx hy).symm

theorem weightedKernel_outer_integrable {lam d u v r s : ℝ}
    (hu : 0<u) (hr : 0<r) (huv : u≤v) (hrs : r≤s) (hvs : v+s<1) :
    IntervalIntegrable (fun x => ∫ y in r..s, weightedKernel lam d x y) volume u v := by
  have hc := continuous_clippedWeightedKernel (lam:=lam) (d:=d) hu hr huv hrs hvs
  have hcont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) hc r s
  apply ContinuousOn.intervalIntegrable_of_Icc huv
  apply hcont.continuousOn.congr
  intro x hx
  exact weightedKernel_inner_integral_eq_clipped hrs hx

def weightedChordKernel (lam d u v r s x y : ℝ) : ℝ :=
  affineWeight lam d x*affineWeight lam d y*
    chord u v (chord r s (kernel u r) (kernel u s) y)
      (chord r s (kernel v r) (kernel v s) y) x

theorem continuous_weightedChordKernel (lam d u v r s : ℝ) :
    Continuous (Function.uncurry (weightedChordKernel lam d u v r s)) := by
  unfold Function.uncurry weightedChordKernel affineWeight chord
  fun_prop

theorem integral_weightedKernel_le_chord {lam d u v r s : ℝ}
    (hd : 0<d) (hu : 0<u) (hr : 0<r) (huv : u<v) (hrs : r<s)
    (hvs : v+s<1) (hvlam : v≤lam) (hslam : s≤lam) :
    (∫ x in u..v, ∫ y in r..s, weightedKernel lam d x y) ≤
      leftMass lam d u v*leftMass lam d r s*kernel u r+
      leftMass lam d u v*rightMass lam d r s*kernel u s+
      rightMass lam d u v*leftMass lam d r s*kernel v r+
      rightMass lam d u v*rightMass lam d r s*kernel v s := by
  have hc := continuous_weightedChordKernel lam d u v r s
  have hcout := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) hc r s
  calc
    _ ≤ (∫ x in u..v, ∫ y in r..s, weightedChordKernel lam d u v r s x y) := by
      apply intervalIntegral.integral_mono_on huv.le
        (weightedKernel_outer_integrable hu hr huv.le hrs.le hvs)
        (hcout.intervalIntegrable u v)
      intro x hx
      have hc' : Continuous (weightedChordKernel lam d u v r s x) :=
        hc.comp (continuous_const.prodMk continuous_id)
      apply intervalIntegral.integral_mono_on hrs.le
        (weightedKernel_inner_integrable hu hr huv.le hrs.le hvs hx)
        (hc'.intervalIntegrable r s)
      intro y hy
      exact kernel_weighted_rectangle_chord hd hu hr huv hrs hvs hvlam hslam
        hx.1 hx.2 hy.1 hy.2
    _ = _ := integral_weighted_rectangle_chord hd.ne' huv hrs

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.integral_weightedKernel_le_chord
