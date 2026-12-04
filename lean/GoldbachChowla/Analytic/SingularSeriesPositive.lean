import GoldbachChowla.Basic.Parameters
import GoldbachChowla.Basic.EventuallyEven
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-! Convergence and positivity of the actual Euler-product expression in
Basic.Parameters. The prime-indexed reciprocal square series is dominated
by the ordinary p-series through the injection p ↦ p - 1. No analytic
positivity field or additional axiom is used. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

abbrev OddPrimeIndex := {p : ℕ // p.Prime ∧ 2 < p}

def primeEulerDefect (p : OddPrimeIndex) : ℝ :=
  1 / (((p.val : ℝ) - 1) ^ 2)

def primeEulerFactor (p : OddPrimeIndex) : ℝ := 1 - primeEulerDefect p

def primeEulerProduct : ℝ := ∏' p : OddPrimeIndex, primeEulerFactor p

theorem primeEulerDefect_nonneg (p : OddPrimeIndex) : 0 ≤ primeEulerDefect p := by
  unfold primeEulerDefect
  positivity

theorem primeEulerDefect_le_quarter (p : OddPrimeIndex) :
    primeEulerDefect p ≤ 1 / 4 := by
  have hp : (3 : ℝ) ≤ p.val := by exact_mod_cast (show 3 ≤ p.val by omega)
  have hd : 0 < ((p.val : ℝ) - 1) ^ 2 := by nlinarith
  unfold primeEulerDefect
  apply (div_le_iff₀ hd).mpr
  nlinarith

theorem primeEulerFactor_pos (p : OddPrimeIndex) : 0 < primeEulerFactor p := by
  unfold primeEulerFactor
  have h := primeEulerDefect_le_quarter p
  linarith

theorem primeEulerDefect_summable : Summable primeEulerDefect := by
  have hall : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hinj : Function.Injective (fun p : OddPrimeIndex => p.val - 1) := by
    intro p q hpq
    change p.val - 1 = q.val - 1 at hpq
    apply Subtype.ext
    have hp := p.property.2
    have hq := q.property.2
    omega
  have h := hall.comp_injective hinj
  apply h.congr
  intro p
  unfold primeEulerDefect
  change 1 / (((p.val - 1 : ℕ) : ℝ) ^ 2) = 1 / (((p.val : ℝ) - 1) ^ 2)
  rw [Nat.cast_sub (show 1 ≤ p.val by have hp := p.property.2; omega), Nat.cast_one]

private theorem primeEulerFactor_log_bound (p : OddPrimeIndex) :
    ‖Real.log (primeEulerFactor p)‖ ≤ (3 / 2) * primeEulerDefect p := by
  let a : ℝ := primeEulerDefect p
  have ha : 0 ≤ a := primeEulerDefect_nonneg p
  have hquarter : a ≤ 1 / 4 := primeEulerDefect_le_quarter p
  have hpos : 0 < 1 - a := by linarith
  have hn : ‖(-(a : ℂ))‖ = a := by
    simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  have hsmall : ‖(-(a : ℂ))‖ ≤ 1 / 2 := by rw [hn]; linarith
  have hc := Complex.norm_log_one_add_half_le_self hsmall
  change ‖Real.log (1 - a)‖ ≤ (3 / 2) * a
  calc
    ‖Real.log (1 - a)‖ = ‖Complex.log ((1 - a : ℝ) : ℂ)‖ := by
      rw [← Complex.ofReal_log hpos.le, Complex.norm_real]
    _ = ‖Complex.log (1 + -(a : ℂ))‖ := by
      congr 2
      push_cast
      ring
    _ ≤ (3 / 2) * ‖(-(a : ℂ))‖ := hc
    _ = (3 / 2) * a := by rw [hn]

theorem primeEulerFactor_log_summable :
    Summable (fun p : OddPrimeIndex => Real.log (primeEulerFactor p)) :=
  (primeEulerDefect_summable.mul_left (3 / 2)).of_norm_bounded
    primeEulerFactor_log_bound

theorem primeEulerProduct_hasProd :
    HasProd primeEulerFactor
      (Real.exp (∑' p : OddPrimeIndex, Real.log (primeEulerFactor p))) := by
  apply HasProd.congr_fun primeEulerFactor_log_summable.hasSum.rexp
  intro p
  exact (Real.exp_log (primeEulerFactor_pos p)).symm

theorem primeEulerFactor_multipliable : Multipliable primeEulerFactor :=
  ⟨_, primeEulerProduct_hasProd⟩

theorem primeEulerProduct_pos : 0 < primeEulerProduct := by
  unfold primeEulerProduct
  rw [primeEulerProduct_hasProd.tprod_eq]
  exact Real.exp_pos _

theorem singularSeries_pos (N : ℕ) : 0 < singularSeries N := by
  change 0 < 2 * primeEulerProduct *
    ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  apply mul_pos (mul_pos (by norm_num) primeEulerProduct_pos)
  apply Finset.prod_pos
  intro p hp
  have hpn : 2 < p := (Finset.mem_filter.mp hp).2
  have hpr : (2 : ℝ) < p := by exact_mod_cast hpn
  exact div_pos (by linarith) (by linarith)

theorem singularSeries_ge_base (N : ℕ) : 2 * primeEulerProduct ≤ singularSeries N := by
  have hprod : 1 ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    calc
      (1 : ℝ) = ∏ _p ∈ N.primeFactors.filter (fun p => 2 < p), (1 : ℝ) := by simp
      _ ≤ _ := by
        apply Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
        intro p hp
        have hpn : 2 < p := (Finset.mem_filter.mp hp).2
        have hpr : (2 : ℝ) < p := by exact_mod_cast hpn
        apply (le_div_iff₀ (show 0 < (p : ℝ) - 2 by linarith)).mpr
        linarith
  change 2 * primeEulerProduct ≤ 2 * primeEulerProduct * _
  calc
    2 * primeEulerProduct = 2 * primeEulerProduct * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod
      (mul_nonneg (by norm_num) primeEulerProduct_pos.le)

theorem mainScale_pos (s : Shell) {N : ℕ} (hN : 0 < N) : 0 < mainScale s N := by
  exact mul_pos (singularSeries_pos N) (shellLength_pos s hN)

theorem eventuallyEven_mainScale_pos (s : Shell) :
    EventuallyEven (fun N => 0 < mainScale s N) :=
  ⟨1, fun N hN _ => mainScale_pos s (by omega)⟩

end GoldbachChowla
