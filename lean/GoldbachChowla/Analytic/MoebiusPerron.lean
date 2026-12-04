import GoldbachChowla.Analytic.CoefficientSmoothedPerron
import GoldbachChowla.Analytic.RegularizedInverseZeta

/-! Smoothed Perron formulas for the actual Moebius coefficients and the
actual coefficients mu(n)/n. Absolute convergence is proved using Mathlib's
Moebius L-series; the integrand is the genuine regularized inverse zeta.
There is no assumed inverse-zeta decay or ordinary-error estimate. -/
set_option autoImplicit false
noncomputable section
open Set Function Filter Complex Real MeasureTheory

namespace GoldbachChowla

def moebiusDivNatCoeff (n : ℕ) : ℂ := (ArithmeticFunction.moebius n : ℂ)/(n : ℂ)

theorem moebiusDivNat_term_eq (s : ℂ) (n : ℕ) :
    LSeries.term moebiusDivNatCoeff s n =
      LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) (s+1) n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
      moebiusDivNatCoeff, cpow_add s 1 (by exact_mod_cast hn), cpow_one]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

theorem moebiusDivNat_LSeries_eq (s : ℂ) :
    LSeries moebiusDivNatCoeff s =
      LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) (s+1) := by
  exact tsum_congr (moebiusDivNat_term_eq s)

theorem moebiusDivNat_LSeriesSummable {s : ℂ} (hs : 0 < s.re) :
    LSeriesSummable moebiusDivNatCoeff s := by
  have hs' : 1 < (s+1).re := by simp only [add_re, one_re]; linarith
  have h := ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs'
  exact h.congr (fun n => (moebiusDivNat_term_eq s n).symm)

theorem moebiusDivNat_LSeries_eq_regularized {s : ℂ} (hs : 0 < s.re) :
    LSeries moebiusDivNatCoeff s = regularizedInverseZeta (s+1) := by
  rw [moebiusDivNat_LSeries_eq]
  exact (regularizedInverseZeta_eq_LSeries_moebius
    (by simp only [add_re,one_re]; linarith)).symm

def moebiusSmoothedSum (ν : ℝ → ℝ) (ε X : ℝ) : ℂ :=
  coefficientSmoothedSum (fun n => (ArithmeticFunction.moebius n : ℂ)) ν ε X

def moebiusDivNatSmoothedSum (ν : ℝ → ℝ) (ε X : ℝ) : ℂ :=
  coefficientSmoothedSum moebiusDivNatCoeff ν ε X

def moebiusSmoothedPerronIntegrand (ν : ℝ → ℝ) (ε X : ℝ) (s : ℂ) : ℂ :=
  regularizedInverseZeta s * mellin (fun x => (Smooth1 ν ε x : ℂ)) s * (X : ℂ)^s

def moebiusDivNatSmoothedPerronIntegrand (ν : ℝ → ℝ) (ε X : ℝ) (s : ℂ) : ℂ :=
  regularizedInverseZeta (s+1) * mellin (fun x => (Smooth1 ν ε x : ℂ)) s * (X : ℂ)^s

theorem verticalIntegralPrime_congr_line (f g : ℂ → ℂ) (σ : ℝ)
    (hfg : ∀ t : ℝ, f (σ+t*I) = g (σ+t*I)) :
    VerticalIntegral' f σ = VerticalIntegral' g σ := by
  unfold VerticalIntegral' VerticalIntegral
  exact congrArg (fun z : ℂ => (1/(2*(Real.pi : ℂ)*I)) • (I • z))
    (integral_congr_ae (Filter.Eventually.of_forall hfg))

theorem moebiusSmoothedPerron {ν : ℝ → ℝ}
    (hν : ContDiff ℝ 1 ν) (hpos : ∀ x > 0, 0 ≤ ν x)
    (hsupp : support ν ⊆ Icc (1/2) 2)
    (hmass : ∫ x in Ioi (0 : ℝ), ν x/x = 1)
    {X : ℝ} (hX : 0 < X) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {σ : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2) :
    moebiusSmoothedSum ν ε X = VerticalIntegral' (moebiusSmoothedPerronIntegrand ν ε X) σ := by
  have hsum : LSeriesSummable (fun n => (ArithmeticFunction.moebius n : ℂ)) (σ : ℂ) :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr (by simpa using hσ)
  apply (coefficientSmoothedPerron _ (by simp) hν hpos hsupp hmass hX hε hε1
    (by linarith) hσ2 hsum).trans
  apply verticalIntegralPrime_congr_line
  intro t
  have hre : 1 < ((σ : ℂ)+t*I).re := by simpa using hσ
  dsimp [coefficientSmoothedPerronIntegrand,moebiusSmoothedPerronIntegrand]
  rw [← regularizedInverseZeta_eq_LSeries_moebius hre]

theorem moebiusDivNatSmoothedPerron {ν : ℝ → ℝ}
    (hν : ContDiff ℝ 1 ν) (hpos : ∀ x > 0, 0 ≤ ν x)
    (hsupp : support ν ⊆ Icc (1/2) 2)
    (hmass : ∫ x in Ioi (0 : ℝ), ν x/x = 1)
    {X : ℝ} (hX : 0 < X) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {σ : ℝ} (hσ : 0 < σ) (hσ2 : σ ≤ 2) :
    moebiusDivNatSmoothedSum ν ε X =
      VerticalIntegral' (moebiusDivNatSmoothedPerronIntegrand ν ε X) σ := by
  have hsum : LSeriesSummable moebiusDivNatCoeff (σ : ℂ) :=
    moebiusDivNat_LSeriesSummable (by simpa using hσ)
  apply (coefficientSmoothedPerron _ (by simp [moebiusDivNatCoeff]) hν hpos hsupp hmass
    hX hε hε1 hσ hσ2 hsum).trans
  apply verticalIntegralPrime_congr_line
  intro t
  dsimp [coefficientSmoothedPerronIntegrand,moebiusDivNatSmoothedPerronIntegrand]
  rw [moebiusDivNat_LSeries_eq_regularized (by simpa using hσ)]

/-- The initial-line formula with the literal reciprocal-zeta kernel. -/
theorem moebiusDivNatSmoothedPerron_inverse_zeta {ν : ℝ → ℝ}
    (hν : ContDiff ℝ 1 ν) (hpos : ∀ x > 0, 0 ≤ ν x)
    (hsupp : support ν ⊆ Icc (1/2) 2)
    (hmass : ∫ x in Ioi (0 : ℝ), ν x/x = 1)
    {X : ℝ} (hX : 0 < X) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {σ : ℝ} (hσ : 0 < σ) (hσ2 : σ ≤ 2) :
    moebiusDivNatSmoothedSum ν ε X = VerticalIntegral'
      (fun s => (1/riemannZeta (s+1)) *
        mellin (fun x => (Smooth1 ν ε x : ℂ)) s * (X : ℂ)^s) σ := by
  apply (moebiusDivNatSmoothedPerron hν hpos hsupp hmass hX hε hε1 hσ hσ2).trans
  apply verticalIntegralPrime_congr_line
  intro t
  dsimp [moebiusDivNatSmoothedPerronIntegrand]
  rw [regularizedInverseZeta_of_ne_one (by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith)]

end GoldbachChowla
