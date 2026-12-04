import GoldbachChowla.Analytic.SourceFiniteGridEnvelope
import GoldbachChowla.Basic.Shell

/-! Exact inclusive prefix cuts and shell restriction for the original
unit-sample error. A shell costs two maximal-prefix errors. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

theorem source_prefix_cut_sample {α : Type*} [AddCommMonoid α]
    (f : ℕ → α) (y t : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ n ∈ (Finset.Icc 1 y).filter P, if n ≤ t then f n else 0) =
      ∑ n ∈ (Finset.Icc 1 (min y t)).filter P, f n := by
  rw [← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
  tauto

theorem unitSampleSourcePrefixDiscrepancy_cut (F : Source) (t : ℕ → ℕ) (N q y : ℕ) :
    unitSampleSourcePrefixDiscrepancy (fun N n => if n ≤ t N then F N n else 0) N q y =
      unitSampleSourcePrefixDiscrepancy F N q (min y (t N)) := by
  unfold unitSampleSourcePrefixDiscrepancy fullSourceProgressionPrefix
  rw [source_prefix_cut_sample, source_prefix_cut_sample]

theorem unitSampleSourcePrefixMaxError_cut_le (F : Source) (t : ℕ → ℕ) (N q : ℕ) :
    unitSampleSourcePrefixMaxError (fun N n => if n ≤ t N then F N n else 0) N q ≤
      unitSampleSourcePrefixMaxError F N q := by
  apply unitSampleSourcePrefixMaxError_le_of_prefix_bound
  intro y hy
  rw [unitSampleSourcePrefixDiscrepancy_cut]
  exact abs_unitSampleSourcePrefixDiscrepancy_le_max F N q _ ((min_le_left _ _).trans hy)

theorem unitSampleSourcePrefixMaxError_congr_at_target (F G : Source) (N q : ℕ)
    (hFG : ∀ n, F N n = G N n) :
    unitSampleSourcePrefixMaxError F N q = unitSampleSourcePrefixMaxError G N q := by
  unfold unitSampleSourcePrefixMaxError unitSampleSourcePrefixDiscrepancy fullSourceProgressionPrefix
  simp_rw [hFG]

theorem unitSampleSourcePrefixMaxError_interval_le (F : Source) (a b : ℕ → ℕ)
    (N q : ℕ) (hab : a N ≤ b N) :
    unitSampleSourcePrefixMaxError
      (fun N n => if a N < n ∧ n ≤ b N then F N n else 0) N q ≤
        2 * unitSampleSourcePrefixMaxError F N q := by
  let Fb : Source := fun N n => if n ≤ b N then F N n else 0
  let Fa : Source := fun N n => if n ≤ a N then F N n else 0
  have heq : ∀ n,
      (if a N < n ∧ n ≤ b N then F N n else 0) = Fb N n - Fa N n := by
    intro n
    dsimp [Fb, Fa]
    by_cases ha : n ≤ a N
    · simp [ha, ha.trans hab, show ¬ a N < n by omega]
    · by_cases hb : n ≤ b N <;> simp [ha, hb, show a N < n by omega]
  rw [unitSampleSourcePrefixMaxError_congr_at_target _ (fun N n => Fb N n - Fa N n) N q heq]
  apply unitSampleSourcePrefixMaxError_le_of_prefix_bound
  intro y hy
  rw [unitSampleSourcePrefixDiscrepancy_sub]
  calc
    _ ≤ |unitSampleSourcePrefixDiscrepancy Fb N q y| +
        |unitSampleSourcePrefixDiscrepancy Fa N q y| := abs_sub _ _
    _ ≤ unitSampleSourcePrefixMaxError Fb N q + unitSampleSourcePrefixMaxError Fa N q :=
      add_le_add (abs_unitSampleSourcePrefixDiscrepancy_le_max Fb N q y hy)
        (abs_unitSampleSourcePrefixDiscrepancy_le_max Fa N q y hy)
    _ ≤ unitSampleSourcePrefixMaxError F N q + unitSampleSourcePrefixMaxError F N q :=
      add_le_add (unitSampleSourcePrefixMaxError_cut_le F b N q)
        (unitSampleSourcePrefixMaxError_cut_le F a N q)
    _ = _ := by ring

theorem shellMem_iff_floor_interval (s : Shell) (N n : ℕ) :
    shellMem s N n ↔ Nat.floor (s.left*N) < n ∧ n ≤ Nat.floor (s.right*N) := by
  have hr : 0 ≤ s.right := s.left_pos.le.trans s.left_lt_right.le
  have hleft : 0 ≤ s.left*(N : ℝ) := mul_nonneg s.left_pos.le (Nat.cast_nonneg _)
  have hright : 0 ≤ s.right*(N : ℝ) := mul_nonneg hr (Nat.cast_nonneg _)
  simp only [shellMem, Nat.floor_lt hleft, Nat.le_floor_iff hright]

theorem unitSampleSourcePrefixMaxError_shell_le (F : Source) (s : Shell) (N q : ℕ) :
    unitSampleSourcePrefixMaxError (fun N n => if shellMem s N n then F N n else 0) N q ≤
      2 * unitSampleSourcePrefixMaxError F N q := by
  have heq : ∀ n,
      (if shellMem s N n then F N n else 0) =
        if Nat.floor (s.left*N) < n ∧ n ≤ Nat.floor (s.right*N) then F N n else 0 :=
    fun n => if_congr (shellMem_iff_floor_interval s N n) rfl rfl
  rw [unitSampleSourcePrefixMaxError_congr_at_target _
    (fun M n => if Nat.floor (s.left*M) < n ∧ n ≤ Nat.floor (s.right*M) then F M n else 0)
    N q heq]
  exact unitSampleSourcePrefixMaxError_interval_le F _ _ N q
    (Nat.floor_mono (mul_le_mul_of_nonneg_right s.left_lt_right.le (Nat.cast_nonneg N)))

end GoldbachChowla
