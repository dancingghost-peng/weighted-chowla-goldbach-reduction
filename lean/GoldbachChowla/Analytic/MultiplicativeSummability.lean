import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! A converse bound for nonnegative multiplicative series. Uniform bounds
on the finite products of their genuine local sums control all finite sums. -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped BigOperators

namespace GoldbachChowla

theorem multiplicative_sum_range_le_local_product {f : ℕ → ℝ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hfm : ∀ {m n}, m.Coprime n → f (m*n) = f m*f n)
    (hfn : ∀ n, 0 ≤ f n)
    (hlocal : ∀ {p : ℕ}, p.Prime → Summable (fun k : ℕ => ‖f (p^k)‖))
    (k : ℕ) :
    (∑ n ∈ Finset.range (k+1), f n) ≤
      ∏ p ∈ (k+1).primesBelow, ∑' e : ℕ, f (p^e) := by
  obtain ⟨hs,hh⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    hf1 hfm hlocal (k+1)
  let e : Fin k → Nat.smoothNumbers (k+1) := fun i =>
    ⟨i.val+1,Nat.mem_smoothNumbers_of_lt (by omega) (by omega)⟩
  have he : Function.Injective e := by
    intro i j hij
    have h := congrArg (fun x : Nat.smoothNumbers (k+1) => x.val) hij
    apply Fin.ext
    dsimp [e] at h
    omega
  have hs' : Summable (fun n : Nat.smoothNumbers (k+1) => f n) := hs.of_norm
  have hle : (∑' i : Fin k, f (i.val+1)) ≤
      ∑' n : Nat.smoothNumbers (k+1), f n := by
    exact Summable.tsum_le_tsum_of_inj e he (fun n _ => hfn n) (fun _ => le_rfl)
      (hasSum_fintype _).summable hs'
  rw [hh.tsum_eq,tsum_fintype] at hle
  change (∑ i : Fin k, (fun j : ℕ => f (j+1)) i) ≤ _ at hle
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => f (j+1)) k] at hle
  simpa only [Finset.sum_range_succ',hf0,add_zero] using hle

theorem multiplicative_summable_of_local_products_bounded {f : ℕ → ℝ} {C : ℝ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hfm : ∀ {m n}, m.Coprime n → f (m*n) = f m*f n)
    (hfn : ∀ n, 0 ≤ f n)
    (hlocal : ∀ {p : ℕ}, p.Prime → Summable (fun k : ℕ => ‖f (p^k)‖))
    (hproducts : ∀ M : ℕ, (∏ p ∈ M.primesBelow, ∑' e : ℕ, f (p^e)) ≤ C) :
    Summable f ∧ (∑' n : ℕ, f n) ≤ C := by
  have hC : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 1).trans
    (by simpa using hproducts 0)
  have hsum : ∀ M : ℕ, (∑ n ∈ Finset.range M, f n) ≤ C := by
    intro M
    cases M with
    | zero => simpa using hC
    | succ k =>
        exact (multiplicative_sum_range_le_local_product hf0 hf1 hfm hfn hlocal k).trans
          (hproducts (k+1))
  exact ⟨summable_of_sum_range_le hfn hsum,Real.tsum_le_of_sum_range_le hfn hsum⟩

end GoldbachChowla
