import GoldbachChowla.Analytic.MultiplicativeSummability
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Elementary finite Euler-product majorants used to discharge the
absolute-moment estimates for the concrete GY kernel. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

theorem finite_prod_one_add_le_exp_tsum {u : ℕ → ℝ}
    (hu : Summable u) (hn : ∀ n, 0 ≤ u n) (s : Finset ℕ) :
    (∏ n ∈ s, (1+u n)) ≤ Real.exp (∑' n : ℕ, u n) := by
  calc
    _ ≤ ∏ n ∈ s, Real.exp (u n) := by
      apply Finset.prod_le_prod₀ (fun n _ => by linarith [hn n])
      intro n _
      linarith [Real.add_one_le_exp (u n)]
    _ = Real.exp (∑ n ∈ s, u n) := (Real.exp_sum s u).symm
    _ ≤ _ := Real.exp_le_exp.mpr (Summable.sum_le_tsum s (fun n _ => hn n) hu)

theorem prime_finite_bad_product_le {D : ℕ → ℝ} {N : ℕ} (hN : N ≠ 0)
    (hD : ∀ p, p.Prime → 1 ≤ D p) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, if p ∣ N then D p else 1) ≤ ∏ p ∈ N.primeFactors, D p := by
  classical
  rw [← Finset.prod_filter]
  have hsub : s.filter (fun p => p ∣ N) ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨hps,hpd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hs p hps,hpd,hN⟩
  have hprod0 : 0 ≤ ∏ p ∈ s.filter (fun p => p ∣ N), D p :=
    Finset.prod_nonneg (fun p hp => zero_le_one.trans (hD p (hs p (Finset.mem_filter.mp hp).1)))
  have hrest : 1 ≤ ∏ p ∈ N.primeFactors \ s.filter (fun p => p ∣ N), D p := by
    calc
      (1 : ℝ) = ∏ _p ∈ N.primeFactors \ s.filter (fun p => p ∣ N), (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
        (fun p hp => hD p (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1))
  rw [← Finset.prod_sdiff hsub]
  nlinarith

theorem prime_finite_local_product_bound {u D F : ℕ → ℝ} {N : ℕ}
    (hN : N ≠ 0) (hu : Summable u) (hun : ∀ n, 0 ≤ u n)
    (hD : ∀ p, p.Prime → 1 ≤ D p)
    (hF : ∀ p, p.Prime → 0 ≤ F p)
    (hb : ∀ p, p.Prime → F p ≤ (1+u p)*(if p ∣ N then D p else 1))
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, F p) ≤ Real.exp (∑' n : ℕ, u n)*(∏ p ∈ N.primeFactors, D p) := by
  have hbase0 : 0 ≤ ∏ p ∈ s, (1+u p) :=
    Finset.prod_nonneg (fun p _ => by linarith [hun p])
  have hbad0 : 0 ≤ ∏ p ∈ s, (if p ∣ N then D p else 1) := by
    apply Finset.prod_nonneg
    intro p hp
    split_ifs
    · exact zero_le_one.trans (hD p (hs p hp))
    · norm_num
  calc
    _ ≤ ∏ p ∈ s, ((1+u p)*(if p ∣ N then D p else 1)) :=
      Finset.prod_le_prod₀ (fun p hp => hF p (hs p hp)) (fun p hp => hb p (hs p hp))
    _ = (∏ p ∈ s, (1+u p))*(∏ p ∈ s, if p ∣ N then D p else 1) := Finset.prod_mul_distrib
    _ ≤ Real.exp (∑' n : ℕ, u n)*(∏ p ∈ N.primeFactors, D p) :=
      mul_le_mul (finite_prod_one_add_le_exp_tsum hu hun s)
        (prime_finite_bad_product_le hN hD s hs) hbad0 (Real.exp_pos _).le

end GoldbachChowla
