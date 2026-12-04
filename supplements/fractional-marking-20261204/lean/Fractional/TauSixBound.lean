import GoldbachChowla.Analytic.DivisorCubeHarmonic

/-! Elementary sixfold-divisor summatory bound. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.PublicSupplement.Fractional
open ArithmeticFunction

def tauPower (k : ℕ) : ArithmeticFunction ℝ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℝ)^k

theorem tauPower_mult (k : ℕ) : (tauPower k).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.natCast.pow

theorem tauPower_nonneg (k n : ℕ) : 0 ≤ tauPower k n := by
  induction k generalizing n with
  | zero => simp [tauPower, ArithmeticFunction.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [tauPower, pow_succ, ArithmeticFunction.coe_mul_zeta_apply]
    exact Finset.sum_nonneg (fun d hd => ih d)

theorem tauPower_succ (k n : ℕ) :
    tauPower (k+1) n = ∑ d ∈ n.divisors, tauPower k d := by
  rw [tauPower, pow_succ, ArithmeticFunction.coe_mul_zeta_apply]
  rfl

theorem tauPower_prime (k ell : ℕ) (hell : ell.Prime) : tauPower k ell = k := by
  induction k with
  | zero => simp [tauPower, ArithmeticFunction.one_apply, hell.ne_one]
  | succ k ih =>
    rw [tauPower_succ, hell.divisors]
    have h1 := (tauPower_mult k).map_one
    rw [Finset.sum_pair hell.ne_one.symm, h1, ih]
    push_cast
    ring

theorem tauPower_squarefree (k n : ℕ) (hn : Squarefree n) :
    tauPower k n = (k : ℝ)^n.primeFactors.card := by
  rw [← (tauPower_mult k).prod_primeFactors hn]
  calc
    _ = ∏ _ell ∈ n.primeFactors, (k : ℝ) := by
      apply Finset.prod_congr rfl
      intro ell hell
      exact tauPower_prime k ell (Nat.prime_of_mem_primeFactors hell)
    _ = _ := by simp

theorem tauPower_reciprocal_sum (k N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, tauPower k n/(n : ℝ)) ≤ (realHarmonic N)^k := by
  induction k with
  | zero =>
    by_cases hN : N = 0
    · simp [hN]
    · have h1 : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      simp only [tauPower, pow_zero, ArithmeticFunction.one_apply, ite_div,
        zero_div, pow_zero]
      simp [h1]
  | succ k ih =>
    have heq : ∀ n, tauPower (k+1) n =
        ∑ d ∈ n.divisors, tauPower k d *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ) (n/d) := by
      intro n
      rw [tauPower, pow_succ, ArithmeticFunction.mul_apply]
      change (∑ x ∈ n.divisorsAntidiagonal,
        tauPower k x.1*(ArithmeticFunction.zeta : ArithmeticFunction ℝ) x.2) = _
      exact Nat.sum_divisorsAntidiagonal
        (fun a b => tauPower k a*(ArithmeticFunction.zeta : ArithmeticFunction ℝ) b)
    simp_rw [heq]
    apply (reciprocal_divisor_convolution_sum_le _ _ N
      (tauPower_nonneg k) (fun n => by
        change (0 : ℝ) ≤ (ArithmeticFunction.zeta n : ℝ)
        positivity)).trans
    have hz : (∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) n/(n : ℝ)) = realHarmonic N := by
      apply Finset.sum_congr rfl
      intro n hn
      simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne
        (show n ≠ 0 by have h := (Finset.mem_Icc.mp hn).1; omega)]
    rw [hz, pow_succ]
    exact mul_le_mul_of_nonneg_right ih (realHarmonic_nonneg N)

theorem tauPower_sum (k N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, tauPower (k+1) n) ≤
      (N : ℝ)*(realHarmonic N)^k := by
  simp_rw [tauPower_succ]
  apply (paper_generic_divisor_mean_bound (tauPower k) (tauPower_nonneg k) N).trans
  exact mul_le_mul_of_nonneg_left (tauPower_reciprocal_sum k N) (Nat.cast_nonneg N)

theorem squarefree_sixPower_sum (S : Finset ℕ) (R : ℕ)
    (hS : S ⊆ Finset.Icc 1 R) (hsq : ∀ d ∈ S, Squarefree d) :
    (∑ d ∈ S, (6 : ℝ)^d.primeFactors.card) ≤
      (R : ℝ)*(1+Real.log R)^5 := by
  calc
    _ = ∑ d ∈ S, tauPower 6 d := by
      apply Finset.sum_congr rfl
      intro d hd
      exact (tauPower_squarefree 6 d (hsq d hd)).symm
    _ ≤ ∑ d ∈ Finset.Icc 1 R, tauPower 6 d :=
      Finset.sum_le_sum_of_subset_of_nonneg hS (fun d hd hnot => tauPower_nonneg 6 d)
    _ ≤ (R : ℝ)*(realHarmonic R)^5 := tauPower_sum 5 R
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg R)
      apply pow_le_pow_left₀ (realHarmonic_nonneg R)
      rw [realHarmonic_eq]
      exact harmonic_le_one_add_log R

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.squarefree_sixPower_sum
