import GoldbachChowla.Reflection.FiniteSplit
import GoldbachChowla.Analytic.SquareExpansion
import Mathlib.NumberTheory.Divisors

/-! Exact complementary-divisor rearrangement of the actual tail operator.
The triangular condition is K*d ≤ m, including equality. No distribution
estimate or rectangular replacement of this domain is used. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

theorem muR_complement_divisor (m k : ℕ) (hk : k ∣ m) :
    muR m * muR k = muR m ^ 2 * muR (m/k) := by
  by_cases hs : Squarefree m
  · have hmult : k*(m/k) = m := Nat.mul_div_cancel' hk
    have hc : k.Coprime (m/k) := Nat.coprime_of_squarefree_mul (by simpa [hmult] using hs)
    have hks : Squarefree k := Squarefree.squarefree_of_dvd hk hs
    have hmk : muR m = muR k * muR (m/k) := by
      unfold muR
      conv_lhs => rw [← hmult, moebius_product, if_pos hc]
      push_cast
      rfl
    have hkone : muR k ^ 2 = 1 := by
      unfold muR
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hks
    have hmone : muR m ^ 2 = 1 := by
      unfold muR
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hs
    rw [hmone, hmk]
    calc
      _ = muR k ^ 2 * muR (m/k) := by ring
      _ = _ := by rw [hkone]
  · have hmzero : muR m = 0 := by
      unfold muR
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
      norm_num
    simp [hmzero]

theorem muR_divisor_complement (m d : ℕ) (hd : d ∈ m.divisors) :
    muR m * muR (m/d) = muR m ^ 2 * muR d := by
  obtain ⟨hdvd, hm⟩ := Nat.mem_divisors.mp hd
  have h := muR_complement_divisor m (m/d) (Nat.div_dvd_of_dvd hdvd)
  simpa only [Nat.div_div_self hdvd hm] using h

theorem sum_positive_reflection (N : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Ico 1 N, f n) = ∑ m ∈ Finset.Ico 1 N, f (N-m) := by
  apply Finset.sum_bij (fun n _ => N-n)
  · intro n hn
    obtain ⟨ha, hb⟩ := Finset.mem_Ico.mp hn
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro n hn m hm h
    have hn' := Finset.mem_Ico.mp hn
    have hm' := Finset.mem_Ico.mp hm
    omega
  · intro m hm
    obtain ⟨ha, hb⟩ := Finset.mem_Ico.mp hm
    refine ⟨N-m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro n hn
    have hn' := Finset.mem_Ico.mp hn
    rw [Nat.sub_sub_self hn'.2.le]

theorem divisors_eq_filter_positive_range (N m : ℕ) (hm : m ∈ Finset.Ico 1 N) :
    m.divisors = (Finset.Ico 1 N).filter (fun d => d ∣ m) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ico]
  obtain ⟨hmpos, hmN⟩ := Finset.mem_Ico.mp hm
  constructor
  · rintro ⟨hd, hm0⟩
    have hdpos := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hd, hm0⟩)
    have hdle := Nat.le_of_dvd (by omega : 0 < m) hd
    exact ⟨⟨hdpos, by omega⟩, hd⟩
  · rintro ⟨_, hd⟩
    exact ⟨hd, by omega⟩

private theorem tail_double_sum (F : Source) (K N : ℕ) :
    largeTail F K N = ∑ n ∈ Finset.Ico 1 N, ∑ k ∈ Finset.Ico 1 N,
      if K ≤ k ∧ k ∣ N-n then
        F N n * muR (N-n) * (muR k * Real.log k) else 0 := by
  unfold largeTail
  rw [Finset.sum_filter, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hK : K ≤ k
  · rw [if_pos hK]
    unfold rawRow hit
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hd : k ∣ N-n <;> simp [hK, hd] <;> ring
  · simp [hK]

theorem largeTail_complementary_divisors (F : Source) (K N : ℕ) :
    largeTail F K N = ∑ m ∈ Finset.Ico 1 N, ∑ d ∈ m.divisors,
      if K*d ≤ m then
        F N (N-m) * muR m ^ 2 * muR d * Real.log ((m/d : ℕ) : ℝ) else 0 := by
  rw [tail_double_sum, sum_positive_reflection N]
  apply Finset.sum_congr rfl
  intro m hm
  have hmN := (Finset.mem_Ico.mp hm).2.le
  rw [Nat.sub_sub_self hmN]
  have hsum : (∑ k ∈ Finset.Ico 1 N,
      if K ≤ k ∧ k ∣ m then F N (N-m) * muR m * (muR k * Real.log k) else 0) =
      ∑ k ∈ m.divisors,
        if K ≤ k then F N (N-m) * muR m * (muR k * Real.log k) else 0 := by
    rw [divisors_eq_filter_positive_range N m hm, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hd : k ∣ m <;> by_cases hc : K ≤ k <;> simp [hd, hc]
  rw [hsum, ← Nat.sum_div_divisors m]
  apply Finset.sum_congr rfl
  intro d hd
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hcut : K ≤ m/d ↔ K*d ≤ m := Nat.le_div_iff_mul_le hdpos
  simp only [hcut]
  by_cases hc : K*d ≤ m
  · simp only [if_pos hc]
    calc
      _ = F N (N-m) * (muR m * muR (m/d)) * Real.log ((m/d : ℕ) : ℝ) := by ring
      _ = _ := by rw [muR_divisor_complement m d hd]; ring
  · simp [hc]

theorem largeTail_triangular (F : Source) (K N : ℕ) (hK : 0 < K) :
    largeTail F K N = ∑ d ∈ Finset.Icc 1 ((N-1)/K), muR d *
      ∑ m ∈ (Finset.Ico 1 N).filter (fun m => K*d ≤ m ∧ d ∣ m),
        F N (N-m) * muR m ^ 2 * Real.log ((m/d : ℕ) : ℝ) := by
  rw [largeTail_complementary_divisors]
  have hfull :
      (∑ m ∈ Finset.Ico 1 N, ∑ d ∈ m.divisors,
        if K*d ≤ m then
          F N (N-m) * muR m ^ 2 * muR d * Real.log ((m/d : ℕ) : ℝ) else 0) =
      ∑ d ∈ Finset.Ico 1 N, muR d *
        ∑ m ∈ (Finset.Ico 1 N).filter (fun m => K*d ≤ m ∧ d ∣ m),
          F N (N-m) * muR m ^ 2 * Real.log ((m/d : ℕ) : ℝ) := by
    calc
      _ = ∑ m ∈ Finset.Ico 1 N, ∑ d ∈ Finset.Ico 1 N,
          if K*d ≤ m ∧ d ∣ m then
            F N (N-m) * muR m ^ 2 * muR d * Real.log ((m/d : ℕ) : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [divisors_eq_filter_positive_range N m hm, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro d _
        by_cases hd : d ∣ m <;> by_cases hc : K*d ≤ m <;> simp [hd, hc]
      _ = ∑ d ∈ Finset.Ico 1 N, ∑ m ∈ Finset.Ico 1 N,
          if K*d ≤ m ∧ d ∣ m then
            F N (N-m) * muR m ^ 2 * muR d * Real.log ((m/d : ℕ) : ℝ) else 0 :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro d _
        rw [Finset.sum_filter, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        by_cases hc : K*d ≤ m ∧ d ∣ m
        · simp only [if_pos hc]
          ring
        · simp [hc]
  rw [hfull]
  symm
  apply Finset.sum_subset
  · intro d hd
    obtain ⟨hdpos, hdle⟩ := Finset.mem_Icc.mp hd
    have hdN := hdle.trans (Nat.div_le_self (N-1) K)
    exact Finset.mem_Ico.mpr ⟨hdpos, by omega⟩
  · intro d _ hdnot
    have hz : (∑ m ∈ (Finset.Ico 1 N).filter (fun m => K*d ≤ m ∧ d ∣ m),
        F N (N-m) * muR m ^ 2 * Real.log ((m/d : ℕ) : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      obtain ⟨hmrange, hcut, _⟩ := Finset.mem_filter.mp hm
      obtain ⟨_, hmN⟩ := Finset.mem_Ico.mp hmrange
      have hdpos : 1 ≤ d := by
        by_contra hn
        have hd0 : d = 0 := by omega
        subst d
        simp_all
      have hdlim : d ≤ (N-1)/K := by
        apply (Nat.le_div_iff_mul_le hK).mpr
        have h := hcut.trans (show m ≤ N-1 by omega)
        simpa only [Nat.mul_comm] using h
      exact False.elim (hdnot (Finset.mem_Icc.mpr ⟨hdpos, hdlim⟩))
    rw [hz, mul_zero]

theorem largeTail_square_divisor_expansion (F : Source) (K N : ℕ) (hK : 0 < K) :
    largeTail F K N = ∑ d ∈ Finset.Icc 1 ((N-1)/K), muR d *
      ∑ m ∈ (Finset.Ico 1 N).filter (fun m => K*d ≤ m ∧ d ∣ m),
        F N (N-m) *
          (∑ b ∈ m.divisors.filter (fun b => b^2 ∣ m), muR b) *
          Real.log ((m/d : ℕ) : ℝ) := by
  rw [largeTail_triangular F K N hK]
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  have hmpos : 0 < m := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1
  rw [muR_sq_eq_sum_square_divisors m hmpos]

end GoldbachChowla
