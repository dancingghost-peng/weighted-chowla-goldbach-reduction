import GoldbachChowla.Analytic.GYKernelEuler
import GoldbachChowla.Analytic.GYKernelEulerConstant

/-! The constant in the actual GY convolution is the paper's singular series. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

theorem gyConvolutionKernel_tsum (N : ℕ) (hN : N ≠ 0) (heven : Even N) :
    (∑' n : ℕ, gyConvolutionKernel N n) = singularSeries N :=
  (gyConvolutionKernel_eulerProduct N hN).unique
    (wheelPrimeFactor_hasProd_singularSeries N hN heven)

end GoldbachChowla
