import Fractional.CorrectionSummability
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A nonnegative Euler-product first logarithmic moment inequality.
The hypotheses are local series at individual primes. No global moment
bound is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.PublicSupplement.Fractional

theorem multiplicative_log_factored_sum_bound {f : ℕ → ℝ}
    (hf1 : f 1=1)
    (hfm : ∀ {m n}, m.Coprime n → f (m*n)=f m*f n)
    (hfn : ∀ n, 0≤f n)
    (hlocal : ∀ {p : ℕ}, p.Prime → Summable (fun e : ℕ => f (p^e)))
    (hloglocal : ∀ {p : ℕ}, p.Prime →
      Summable (fun e : ℕ => f (p^e)*Real.log ((p^e : ℕ) : ℝ)))
    (s : Finset ℕ) :
    Summable (fun n : Nat.factoredNumbers s => f n*Real.log (n : ℕ)) ∧
      (∑' n : Nat.factoredNumbers s, f n*Real.log (n : ℕ)) ≤
        (∏ p∈s with p.Prime, ∑' e : ℕ, f (p^e))*
          ∑ p∈s with p.Prime, ∑' e : ℕ, f (p^e)*Real.log ((p^e : ℕ) : ℝ) := by
  induction s using Finset.induction with
  | empty =>
    rw [Nat.factoredNumbers_empty]
    simp only [Finset.filter_empty,Finset.prod_empty,Finset.sum_empty,mul_zero]
    have hz : (fun n : ({1} : Set ℕ) => f n*Real.log (n : ℕ))=0 := by
      ext n
      have hn : (n : ℕ)=1 := Set.mem_singleton_iff.mp n.property
      simp [hn]
    rw [hz]
    exact ⟨summable_zero, by simp⟩
  | insert p s hp ih =>
    by_cases hpp : p.Prime
    · have hlocalnorm : ∀ {q : ℕ}, q.Prime → Summable (fun e : ℕ => ‖f (q^e)‖) :=
        fun hq => (hlocal hq).norm
      haveI : T3Space ℝ := instT3Space
      obtain ⟨hmass,hmassSum⟩ :=
        EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
          hf1 hfm hlocalnorm s
      have hmass' : Summable (fun n : Nat.factoredNumbers s => f n) := hmass.of_norm
      let A := ∑' e : ℕ, f (p^e)
      let B := ∑' e : ℕ, f (p^e)*Real.log ((p^e : ℕ) : ℝ)
      let P := ∏ q∈s with q.Prime, ∑' e : ℕ, f (q^e)
      let L := ∑ q∈s with q.Prime, ∑' e : ℕ, f (q^e)*Real.log ((q^e : ℕ) : ℝ)
      let T := ∑' n : Nat.factoredNumbers s, f n*Real.log (n : ℕ)
      have hsleft : HasSum (fun x : ℕ × Nat.factoredNumbers s =>
          (f (p^x.1)*Real.log ((p^x.1 : ℕ) : ℝ))*f x.2) (B*P) := by
        exact (hloglocal hpp).hasSum.mul hmassSum
          (summable_mul_of_summable_norm (hloglocal hpp).norm hmass)
      have hsright : HasSum (fun x : ℕ × Nat.factoredNumbers s =>
          f (p^x.1)*(f x.2*Real.log (x.2 : ℕ))) (A*T) := by
        have hih : Summable (fun n : Nat.factoredNumbers s =>
            f n*Real.log (n : ℕ)) := ih.1
        have hprod : Summable (fun x : ℕ × Nat.factoredNumbers s =>
            f (p^x.1)*(f x.2*Real.log (x.2 : ℕ))) :=
          summable_mul_of_summable_norm (hlocal hpp).norm hih.norm
        exact (hlocal hpp).hasSum.mul hih.hasSum hprod
      have heq (x : ℕ × Nat.factoredNumbers s) :
          f ((Nat.equivProdNatFactoredNumbers hpp hp) x)*
              Real.log (((Nat.equivProdNatFactoredNumbers hpp hp) x : ℕ)) =
            (f (p^x.1)*Real.log ((p^x.1 : ℕ) : ℝ))*f x.2+
              f (p^x.1)*(f x.2*Real.log (x.2 : ℕ)) := by
        rw [Nat.equivProdNatFactoredNumbers_apply',
          Nat.factoredNumbers.map_prime_pow_mul hfm hpp hp]
        rw [Nat.cast_mul,Real.log_mul
          (Nat.cast_ne_zero.mpr (pow_ne_zero _ hpp.ne_zero))
          (Nat.cast_ne_zero.mpr (Nat.ne_zero_of_mem_factoredNumbers x.2.property))]
        ring
      have hs : HasSum (fun n : Nat.factoredNumbers (insert p s) =>
          f n*Real.log (n : ℕ)) (B*P+A*T) := by
        rw [← (Nat.equivProdNatFactoredNumbers hpp hp).hasSum_iff]
        simpa only [Function.comp_def,heq] using hsleft.add hsright
      refine ⟨hs.summable, ?_⟩
      rw [hs.tsum_eq,Finset.filter_insert,if_pos hpp,
        Finset.prod_insert (by simp [hp]),Finset.sum_insert (by simp [hp])]
      change B*P+A*T≤(A*P)*(B+L)
      have hA : 1≤A := by
        simpa [hf1] using (Summable.le_tsum (hlocal hpp) 0 (fun e he => hfn (p^e)))
      have hP : 0≤P := Finset.prod_nonneg (fun q hq => tsum_nonneg (fun e => hfn (q^e)))
      have hB : 0≤B := tsum_nonneg (fun e =>
        mul_nonneg (hfn (p^e)) (Real.log_natCast_nonneg (p^e)))
      have hT : T≤P*L := ih.2
      have hAT := mul_le_mul_of_nonneg_left hT (by linarith : 0≤A)
      have hBP := mul_nonneg hB hP
      nlinarith
    · rw [Nat.factoredNumbers_insert s hpp,Finset.filter_insert,if_neg hpp]
      exact ih

theorem multiplicative_log_sum_range_bound {f : ℕ → ℝ}
    (hf0 : f 0=0) (hf1 : f 1=1)
    (hfm : ∀ {m n}, m.Coprime n → f (m*n)=f m*f n)
    (hfn : ∀ n, 0≤f n)
    (hlocal : ∀ {p : ℕ}, p.Prime → Summable (fun e : ℕ => f (p^e)))
    (hloglocal : ∀ {p : ℕ}, p.Prime →
      Summable (fun e : ℕ => f (p^e)*Real.log ((p^e : ℕ) : ℝ)))
    (k : ℕ) :
    (∑ n∈Finset.range (k+1), f n*Real.log n) ≤
      (∏ p∈(k+1).primesBelow, ∑' e : ℕ, f (p^e))*
        ∑ p∈(k+1).primesBelow, ∑' e : ℕ, f (p^e)*Real.log ((p^e : ℕ) : ℝ) := by
  have hs := multiplicative_log_factored_sum_bound hf1 hfm hfn hlocal hloglocal
    (Finset.range (k+1))
  rw [← Nat.smoothNumbers_eq_factoredNumbers] at hs
  let e : Fin k → Nat.smoothNumbers (k+1) := fun i =>
    ⟨i.val+1,Nat.mem_smoothNumbers_of_lt (by omega) (by omega)⟩
  have he : Function.Injective e := by
    intro i j hij
    have hh := congrArg (fun x : Nat.smoothNumbers (k+1) => x.val) hij
    apply Fin.ext
    dsimp [e] at hh
    omega
  have hle : (∑' i : Fin k, f (i.val+1)*Real.log ((i.val+1 : ℕ) : ℝ)) ≤
      ∑' n : Nat.smoothNumbers (k+1), f n*Real.log (n : ℕ) := by
    exact Summable.tsum_le_tsum_of_inj e he
      (fun n hn => mul_nonneg (hfn n) (Real.log_natCast_nonneg n))
      (fun i => by simp [e]) (hasSum_fintype _).summable hs.1
  rw [tsum_fintype] at hle
  change (∑ i : Fin k, (fun j : ℕ => f (j+1)*Real.log ((j+1 : ℕ) : ℝ)) i)≤_ at hle
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => f (j+1)*Real.log ((j+1 : ℕ) : ℝ)) k] at hle
  have hh := hle.trans hs.2
  simpa only [Nat.primesBelow,Finset.sum_range_succ',hf0,zero_mul,add_zero] using hh

theorem multiplicative_log_summable_of_local_bounds {f : ℕ → ℝ} {C₀ C₁ : ℝ}
    (hf0 : f 0=0) (hf1 : f 1=1)
    (hfm : ∀ {m n}, m.Coprime n → f (m*n)=f m*f n)
    (hfn : ∀ n, 0≤f n)
    (hlocal : ∀ {p : ℕ}, p.Prime → Summable (fun e : ℕ => f (p^e)))
    (hloglocal : ∀ {p : ℕ}, p.Prime →
      Summable (fun e : ℕ => f (p^e)*Real.log ((p^e : ℕ) : ℝ)))
    (hC₀ : 0≤C₀) (hC₁ : 0≤C₁)
    (hmass : ∀ M : ℕ, (∏ p∈M.primesBelow, ∑' e : ℕ, f (p^e))≤C₀)
    (hlog : ∀ M : ℕ, (∑ p∈M.primesBelow,
      ∑' e : ℕ, f (p^e)*Real.log ((p^e : ℕ) : ℝ))≤C₁) :
    Summable (fun n : ℕ => f n*Real.log n) ∧
      (∑' n : ℕ, f n*Real.log n)≤C₀*C₁ := by
  have hn (n : ℕ) : 0≤f n*Real.log n :=
    mul_nonneg (hfn n) (Real.log_natCast_nonneg n)
  have hs (M : ℕ) : (∑ n∈Finset.range M, f n*Real.log n)≤C₀*C₁ := by
    cases M with
    | zero => simpa using mul_nonneg hC₀ hC₁
    | succ k =>
      apply (multiplicative_log_sum_range_bound hf0 hf1 hfm hfn hlocal hloglocal k).trans
      exact mul_le_mul (hmass (k+1)) (hlog (k+1))
        (Finset.sum_nonneg (fun p hp => tsum_nonneg (fun e => hn (p^e)))) hC₀
  exact ⟨summable_of_sum_range_le hn hs,Real.tsum_le_of_sum_range_le hn hs⟩

end GoldbachChowla.PublicSupplement.Fractional
