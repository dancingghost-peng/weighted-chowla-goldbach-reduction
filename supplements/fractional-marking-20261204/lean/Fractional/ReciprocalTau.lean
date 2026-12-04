import Fractional.UniformSieve
import GoldbachChowla.Analytic.GYKernelUniform
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Elementary sharp leading coefficient for the reciprocal divisor sum.
The proof uses the literal harmonic convolution and a decreasing kernel.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory intervalIntegral
open scoped BigOperators Classical

namespace GoldbachChowla.PublicSupplement.Fractional

def reciprocalTauPrefix (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, reciprocalTauAF n

def logarithmicDivKernel (X t : ℝ) : ℝ := Real.log (X/t)/t

theorem logarithmicDivKernel_antitone {X : ℝ} (hX : 1 ≤ X) :
    AntitoneOn (logarithmicDivKernel X) (Set.Icc 1 X) := by
  intro x hx y hy hxy
  have hxpos : 0 < x := by linarith [hx.1]
  have hypos : 0 < y := by linarith [hy.1]
  have hXpos : 0 < X := by linarith
  have hdiv : X/y ≤ X/x := div_le_div_of_nonneg_left hXpos.le hxpos hxy
  have hlog : Real.log (X/y) ≤ Real.log (X/x) :=
    Real.log_le_log (div_pos hXpos hypos) hdiv
  have hlogpos : 0 ≤ Real.log (X/x) :=
    Real.log_nonneg ((one_le_div hxpos).mpr hx.2)
  unfold logarithmicDivKernel
  exact (div_le_div_of_nonneg_right hlog hypos.le).trans
    (div_le_div_of_nonneg_left hlogpos hxpos hxy)

theorem logarithmicDivKernel_integral {X : ℝ} (hX : 1 ≤ X) :
    (∫ t in (1 : ℝ)..X, logarithmicDivKernel X t) = (Real.log X)^2/2 := by
  have hX0 : X ≠ 0 := by linarith
  let F : ℝ → ℝ := fun t => Real.log X*Real.log t-(Real.log t)^2/2
  have hcont : ContinuousOn (logarithmicDivKernel X) (Set.Icc 1 X) := by
    have hlog : ContinuousOn Real.log (Set.Icc 1 X) := fun t ht =>
      (Real.continuousAt_log (by linarith [ht.1])).continuousWithinAt
    have hh : ContinuousOn (fun t => (Real.log X-Real.log t)/t) (Set.Icc 1 X) :=
      (continuousOn_const.sub hlog).div (continuousOn_id' _) (fun t ht => by linarith [ht.1])
    apply hh.congr
    intro t ht
    simp [logarithmicDivKernel, Real.log_div hX0 (by linarith [ht.1] : t ≠ 0)]
  have hint : IntervalIntegrable (logarithmicDivKernel X) volume 1 X :=
    hcont.intervalIntegrable_of_Icc hX
  have hh : (∫ t in (1 : ℝ)..X, logarithmicDivKernel X t) = F X-F 1 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hint
    intro t ht
    rw [Set.uIcc_of_le hX] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog := Real.hasDerivAt_log ht0
    have hd := (hlog.const_mul (Real.log X)).sub ((hlog.pow 2).div_const 2)
    apply hd.congr_deriv
    simp only [logarithmicDivKernel, Real.log_div hX0 ht0]
    ring
  rw [hh]
  simp [F]
  ring

theorem logarithmicDivKernel_sum_bounds (N : ℕ) (hN : 1 ≤ N) :
    (Real.log N)^2/2 ≤
      ∑ d ∈ Finset.Icc 1 N, logarithmicDivKernel N d ∧
    (∑ d ∈ Finset.Icc 1 N, logarithmicDivKernel N d) ≤
      (Real.log N)^2/2+Real.log N := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ha := logarithmicDivKernel_antitone hNR
  have hlow := AntitoneOn.integral_le_sum_Ico (a := 1) (b := N)
    (f := logarithmicDivKernel N) hN (by simpa using ha)
  have hupp := AntitoneOn.sum_le_integral_Ico (a := 1) (b := N)
    (f := logarithmicDivKernel N) hN (by simpa using ha)
  norm_num only [Nat.cast_one] at hlow hupp
  rw [logarithmicDivKernel_integral hNR] at hlow hupp
  constructor
  · exact hlow.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (by intro d hd; simp only [Finset.mem_Ico, Finset.mem_Icc] at *; omega)
      (fun d hd hnot => by
        have hd' := Finset.mem_Icc.mp hd
        apply div_nonneg
        · apply Real.log_nonneg
          apply (one_le_div (by exact_mod_cast hd'.1 : (0 : ℝ) < d)).mpr
          exact_mod_cast hd'.2
        · exact Nat.cast_nonneg d))
  · have hshift : (∑ i ∈ Finset.Ico 1 N, logarithmicDivKernel N (i+1 : ℕ)) =
        ∑ d ∈ Finset.Icc 2 N, logarithmicDivKernel N d := by
      apply Finset.sum_bij (fun i _ => i+1)
      · intro i hi
        simp only [Finset.mem_Ico, Finset.mem_Icc] at *
        omega
      · intro i hi j hj hij
        omega
      · intro d hd
        have hd' := Finset.mem_Icc.mp hd
        refine ⟨d-1, ?_, ?_⟩
        · simp only [Finset.mem_Ico, Finset.mem_Icc] at *
          omega
        · omega
      · intro i hi
        rfl
    rw [hshift] at hupp
    have hset : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hset, Finset.sum_insert (by simp)]
    simp only [logarithmicDivKernel, Nat.cast_one, div_one] at hupp ⊢
    linarith

theorem reciprocalTauPrefix_eq_harmonic_convolution (N : ℕ) (hN : 0 < N) :
    reciprocalTauPrefix N = ∑ d ∈ Finset.Icc 1 N,
      (1/(d : ℝ))*(harmonic ⌊(N : ℝ)/(d : ℝ)⌋₊ : ℝ) := by
  have hh := dirichlet_partial_convolution
    (dirichletDivideNat (ArithmeticFunction.zeta : ArithmeticFunction ℝ))
    (dirichletDivideNat (ArithmeticFunction.zeta : ArithmeticFunction ℝ))
    (fun _ => (1 : ℝ)) (x := (N : ℝ)) (by exact_mod_cast hN)
  simpa only [reciprocalTauAF, reciprocalNat_zeta_apply, mul_one,
    Nat.floor_natCast, reciprocalTauPrefix, ← realHarmonic_eq, realHarmonic] using hh

theorem reciprocalTauPrefix_sharp_bounds (N : ℕ) (hN : 1 ≤ N) :
    (Real.log N)^2/2 ≤ reciprocalTauPrefix N ∧
    reciprocalTauPrefix N ≤ (Real.log N)^2/2+2*Real.log N+1 := by
  rw [reciprocalTauPrefix_eq_harmonic_convolution N (by omega)]
  have hk := logarithmicDivKernel_sum_bounds N hN
  have hl : (∑ d ∈ Finset.Icc 1 N, logarithmicDivKernel N d) ≤
      ∑ d ∈ Finset.Icc 1 N, (1/(d : ℝ))*(harmonic ⌊(N : ℝ)/(d : ℝ)⌋₊ : ℝ) := by
    apply Finset.sum_le_sum
    intro d hd
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    have hh := log_le_harmonic_floor ((N : ℝ)/(d : ℝ)) (by positivity)
    simpa only [logarithmicDivKernel, div_eq_mul_inv, mul_comm, mul_one] using
      mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hdpos.le)
  have hu : (∑ d ∈ Finset.Icc 1 N,
      (1/(d : ℝ))*(harmonic ⌊(N : ℝ)/(d : ℝ)⌋₊ : ℝ)) ≤
      (∑ d ∈ Finset.Icc 1 N, logarithmicDivKernel N d)+(harmonic N : ℝ) := by
    have hh : (∑ d ∈ Finset.Icc 1 N,
        (1/(d : ℝ))*(harmonic ⌊(N : ℝ)/(d : ℝ)⌋₊ : ℝ)) ≤
        ∑ d ∈ Finset.Icc 1 N, (logarithmicDivKernel N d+1/(d : ℝ)) := by
      apply Finset.sum_le_sum
      intro d hd
      have hd' := Finset.mem_Icc.mp hd
      have hdpos : (0 : ℝ) < d := by exact_mod_cast hd'.1
      have hratio : (1 : ℝ) ≤ (N : ℝ)/(d : ℝ) :=
        (one_le_div hdpos).mpr (by exact_mod_cast hd'.2)
      have hv := harmonic_floor_le_one_add_log _ hratio
      have hm := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 1/(d : ℝ))
      simpa only [logarithmicDivKernel, mul_add, mul_one, div_eq_mul_inv, mul_comm,
        add_comm] using hm
    simpa [Finset.sum_add_distrib, ← realHarmonic_eq, realHarmonic] using hh
  constructor
  · exact hk.1.trans hl
  · have hH := harmonic_le_one_add_log N
    linarith [hu, hk.2]

end GoldbachChowla.PublicSupplement.Fractional
