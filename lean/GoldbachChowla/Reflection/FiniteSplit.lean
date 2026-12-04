import GoldbachChowla.Reflection.Definitions
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! Exact finite arithmetic for an arbitrary real source. Analytic estimates
are not premises of these identities. The cutoff includes equality in the
large tail, and nonunit rows are removed only under actual UnitSupport. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

private theorem rawRow_as_sum (F : Source) (N k : ℕ) :
    rawRow F N k = ∑ n ∈ Finset.Ico 1 N,
      if k ∣ N-n then muR k * Real.log k * (F N n * muR (N-n)) else 0 := by
  unfold rawRow hit
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  by_cases h : k ∣ N-n <;> simp [h]

private theorem moduli_for_n {N n : ℕ} (hn : n ∈ Finset.Ico 1 N) :
    (Finset.Ico 1 N).filter (fun k => k ∣ N-n) = (N-n).divisors := by
  obtain ⟨hnpos, hnlt⟩ := Finset.mem_Ico.mp hn
  ext k
  simp only [Finset.mem_filter, Finset.mem_Ico, Nat.mem_divisors]
  constructor
  · rintro ⟨_, hk⟩
    exact ⟨hk, by omega⟩
  · rintro ⟨hk, hpos⟩
    have hkle := Nat.le_of_dvd (Nat.pos_of_ne_zero hpos) hk
    have hkpos := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hk, hpos⟩)
    exact ⟨⟨by omega, by omega⟩, hk⟩

/-- The actual prime detector followed by interchange of two finite sums. -/
theorem all_moduli (F : Source) (N : ℕ) :
    evalFPrimePair F N = ∑ k ∈ Finset.Ico 1 N, rawRow F N k := by
  unfold evalFPrimePair
  simp_rw [rawRow_as_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  rw [← prime_detector, ← Finset.sum_filter, moduli_for_n hn]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem unitRows_centered (F : Source) (K N : ℕ) :
    rawSmall F K N = signedRows F K N + center F N * centerCoefficient K N := by
  unfold rawSmall signedRows centerCoefficient
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  unfold rawRow row
  ring

/-- Exact decomposition, retaining the nonunit contribution for a general source. -/
theorem split_at_cutoff (F : Source) (K N : ℕ) (hK : K ≤ N) :
    evalFPrimePair F N = signedRows F K N + center F N * centerCoefficient K N +
      nonunitSmall F K N + largeTail F K N := by
  have hSmall : (Finset.Ico 1 N).filter (fun k => k < K) = Finset.Ico 1 K := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  have ht := Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 N)
    (fun k => k < K) (rawRow F N)
  have hu := Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 K)
    (fun k => k.Coprime N) (rawRow F N)
  rw [hSmall] at ht
  simp only [not_lt] at ht
  rw [all_moduli, ← ht, ← hu]
  change rawSmall F K N + nonunitSmall F K N + largeTail F K N = _
  rw [unitRows_centered]

theorem hit_eq_zero_of_not_coprime (F : Source) (hF : UnitSupport F)
    (N k : ℕ) (hk : ¬ k.Coprime N) : hit F N k = 0 := by
  unfold hit
  apply Finset.sum_eq_zero
  intro n hn
  obtain ⟨hrange, hdvd⟩ := Finset.mem_filter.mp hn
  have hnN := (Finset.mem_Ico.mp hrange).2.le
  have hnunit : ¬ n.Coprime N := by
    intro hcop
    have hsub : (N-n).Coprime N := (Nat.coprime_self_sub_left hnN).mpr hcop
    exact hk (Nat.Coprime.of_dvd_left hdvd hsub)
  rw [hF N n hnunit, zero_mul]

theorem nonunitSmall_eq_zero (F : Source) (hF : UnitSupport F) (K N : ℕ) :
    nonunitSmall F K N = 0 := by
  unfold nonunitSmall
  apply Finset.sum_eq_zero
  intro k hk
  have hn := (Finset.mem_filter.mp hk).2
  unfold rawRow
  rw [hit_eq_zero_of_not_coprime F hF N k hn, mul_zero]

theorem primePairMass_as_sum (s : Shell) (N : ℕ) :
    primePairMass s N = ∑ n ∈ Finset.Ico 1 N,
      (if shellMem s N n then primeWeight n else 0) * primeWeight (N-n) := by
  classical
  unfold primePairMass
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hJ : shellMem s N n <;>
    by_cases hp : n.Prime <;> by_cases hq : (N-n).Prime <;>
    simp [hJ, hp, hq, primeWeight]

theorem evalFPrimePair_le_primePairMass (F : Source) (s : Shell) (N : ℕ)
    (hminorant : ∀ n ∈ Finset.Ico 1 N,
      F N n ≤ if shellMem s N n then primeWeight n else 0) :
    evalFPrimePair F N ≤ primePairMass s N := by
  rw [primePairMass_as_sum]
  unfold evalFPrimePair
  apply Finset.sum_le_sum
  intro n hn
  exact mul_le_mul_of_nonneg_right (hminorant n hn) (primeWeight_nonneg (N-n))

/-- Reindex a divisibility row by the actual positive partner quotient. -/
theorem hit_as_reflection (F : Source) (N k : ℕ) (hk : 0 < k) :
    hit F N k = ∑ y ∈ (Finset.Ico 1 N).filter (fun y => k*y < N),
      F N (N-k*y) * muR (k*y) := by
  unfold hit
  apply Finset.sum_bij (fun n _ => (N-n)/k)
  · intro n hn
    obtain ⟨hrange, hdvd⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnpos, hnlt⟩ := Finset.mem_Ico.mp hrange
    have hprod : k * ((N-n)/k) = N-n := Nat.mul_div_cancel' hdvd
    have hpos : 0 < (N-n)/k :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hk
    have hle := Nat.div_le_self (N-n) k
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨hpos, ?_⟩, ?_⟩ <;> omega
  · intro n₁ hn₁ n₂ hn₂ heq
    obtain ⟨hrange₁, hdvd₁⟩ := Finset.mem_filter.mp hn₁
    obtain ⟨hrange₂, hdvd₂⟩ := Finset.mem_filter.mp hn₂
    have hprod₁ : k * ((N-n₁)/k) = N-n₁ := Nat.mul_div_cancel' hdvd₁
    have hprod₂ : k * ((N-n₂)/k) = N-n₂ := Nat.mul_div_cancel' hdvd₂
    have hn₁N := (Finset.mem_Ico.mp hrange₁).2
    have hn₂N := (Finset.mem_Ico.mp hrange₂).2
    rw [heq] at hprod₁
    omega
  · intro y hy
    obtain ⟨hrange, hky⟩ := Finset.mem_filter.mp hy
    have hypos := (Finset.mem_Ico.mp hrange).1
    have hprodpos : 0 < k*y := Nat.mul_pos hk hypos
    have hmem : N-k*y ∈ (Finset.Ico 1 N).filter (fun n => k ∣ N-n) := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [Nat.sub_sub_self hky.le]
      exact dvd_mul_right k y
    refine ⟨N-k*y, hmem, ?_⟩
    rw [Nat.sub_sub_self hky.le, Nat.mul_div_cancel_left y hk]
  · intro n hn
    obtain ⟨hrange, hdvd⟩ := Finset.mem_filter.mp hn
    have hnle := (Finset.mem_Ico.mp hrange).2.le
    rw [Nat.mul_div_cancel' hdvd, Nat.sub_sub_self hnle]

/-- Finite affine reflection, retaining the coprimality mask and the actual source. -/
theorem rawRow_reflection (F : Source) (N k : ℕ) (hk : 0 < k) :
    rawRow F N k = muR k ^ 2 * Real.log k *
      ∑ y ∈ ((Finset.Ico 1 N).filter (fun y => k*y < N)).filter
        (fun y => k.Coprime y), muR y * F N (N-k*y) := by
  unfold rawRow
  conv_lhs => rw [hit_as_reflection F N k hk, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  calc
    muR k * Real.log k * (F N (N-k*y) * muR (k*y)) =
        Real.log k * F N (N-k*y) * (muR k * muR (k*y)) := by ring
    _ = Real.log k * F N (N-k*y) *
        (if k.Coprime y then muR k ^ 2 * muR y else 0) := by rw [signed_mirror]
    _ = _ := by
      by_cases hc : k.Coprime y
      · simp only [if_pos hc]
        ring
      · simp [hc]

theorem rawSmall_reflection (F : Source) (K N : ℕ) :
    rawSmall F K N = ∑ k ∈ unitModuli K N, muR k ^ 2 * Real.log k *
      ∑ y ∈ ((Finset.Ico 1 N).filter (fun y => k*y < N)).filter
        (fun y => k.Coprime y), muR y * F N (N-k*y) := by
  unfold rawSmall
  apply Finset.sum_congr rfl
  intro k hk
  have hkpos : 0 < k := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).1
  exact rawRow_reflection F N k hkpos

theorem split_at_cutoff_unit (F : Source) (hF : UnitSupport F)
    (K N : ℕ) (hK : K ≤ N) :
    evalFPrimePair F N = signedRows F K N + center F N * centerCoefficient K N +
      largeTail F K N := by
  rw [split_at_cutoff F K N hK, nonunitSmall_eq_zero F hF K N, add_zero]

theorem completeCore_raw (F : Source) (K : ℕ → ℕ) (S : ℕ → ℝ) (N : ℕ) :
    completeCore F K S N = -rawSmall F (K N) N / Real.log N +
      ((S N + centerCoefficient (K N) N) * center F N) / Real.log N := by
  unfold completeCore
  rw [unitRows_centered]
  ring

/-- The finite ledger before any estimates for the tail or center coefficient. -/
theorem finite_ledger (F : Source) (hF : UnitSupport F)
    (K : ℕ → ℕ) (S : ℕ → ℝ) (N : ℕ)
    (hK : K N ≤ N) (hlog : Real.log N ≠ 0) :
    evalFPrimePair F N = largeTail F (K N) N - Real.log N * completeCore F K S N +
      (S N + centerCoefficient (K N) N) * center F N := by
  have hcore : Real.log N * completeCore F K S N =
      S N * center F N - signedRows F (K N) N := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hlog
  rw [split_at_cutoff_unit F hF (K N) N hK]
  rw [hcore]
  ring

/-- An explicit ordinary residual, obtained from the actual finite tail and
center coefficient. Proving this residual small remains an analytic task. -/
def ordinaryLedgerError (F : Source) (K : ℕ → ℕ) (S length : ℕ → ℝ)
    (density : ℝ) (N : ℕ) : ℝ :=
  largeTail F (K N) N - density * (S N * length N) +
    (S N + centerCoefficient (K N) N) * center F N

theorem finite_ledger_with_error (F : Source) (hF : UnitSupport F)
    (K : ℕ → ℕ) (S length : ℕ → ℝ) (density : ℝ) (N : ℕ)
    (hK : K N ≤ N) (hlog : Real.log N ≠ 0) :
    evalFPrimePair F N = density * (S N * length N) -
      Real.log N * completeCore F K S N + ordinaryLedgerError F K S length density N := by
  rw [finite_ledger F hF K S N hK hlog]
  unfold ordinaryLedgerError
  ring

end GoldbachChowla
