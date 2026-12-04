import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! A genuine moving logarithmic grid for integer prime axes.  Its
integer windows are exactly the natural points of the real half-open
exponential intervals.  Empty intervals remain in the finite grid.
This module is finite geometry, with no prime-distribution premise. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

def sourcePrimeLogGridLower (δ : ℝ) (j : ℕ) : ℝ := (j : ℝ) * δ

def sourcePrimeLogGridUpper (δ : ℝ) (j : ℕ) : ℝ := ((j + 1 : ℕ) : ℝ) * δ

def sourcePrimeLogGridLowerNat (δ : ℝ) (j : ℕ) : ℕ :=
  Nat.ceil (Real.exp (sourcePrimeLogGridLower δ j)) - 1

def sourcePrimeLogGridUpperNat (δ : ℝ) (j : ℕ) : ℕ :=
  Nat.ceil (Real.exp (sourcePrimeLogGridUpper δ j)) - 1

def sourcePrimeLogGridAxis (δ : ℝ) (j : ℕ) : Finset ℕ :=
  Finset.Ioc (sourcePrimeLogGridLowerNat δ j) (sourcePrimeLogGridUpperNat δ j)

def sourcePrimeLogGridIndex (δ : ℝ) (p : ℕ) : ℕ := Nat.floor (Real.log (p : ℝ) / δ)

theorem sourcePrimeLogGrid_width (δ : ℝ) (j : ℕ) :
    sourcePrimeLogGridUpper δ j - sourcePrimeLogGridLower δ j = δ := by
  simp only [sourcePrimeLogGridUpper, sourcePrimeLogGridLower, Nat.cast_add, Nat.cast_one]
  ring

theorem mem_sourcePrimeLogGridAxis_iff_exp (δ : ℝ) (j p : ℕ) :
    p ∈ sourcePrimeLogGridAxis δ j ↔
      Real.exp (sourcePrimeLogGridLower δ j) ≤ (p : ℝ) ∧
        (p : ℝ) < Real.exp (sourcePrimeLogGridUpper δ j) := by
  have hlo : 0 < Nat.ceil (Real.exp (sourcePrimeLogGridLower δ j)) :=
    Nat.ceil_pos.mpr (Real.exp_pos _)
  have hhi : 0 < Nat.ceil (Real.exp (sourcePrimeLogGridUpper δ j)) :=
    Nat.ceil_pos.mpr (Real.exp_pos _)
  simp only [sourcePrimeLogGridAxis, sourcePrimeLogGridLowerNat, sourcePrimeLogGridUpperNat,
    Finset.mem_Ioc]
  constructor
  · intro hp
    refine ⟨Nat.ceil_le.mp (by omega), Nat.lt_ceil.mp (by omega)⟩
  · intro hp
    have hpl := Nat.ceil_le.mpr hp.1
    have hpu := Nat.lt_ceil.mpr hp.2
    omega

theorem sourcePrimeLogGridAxis_mem_pos (δ : ℝ) (j p : ℕ)
    (hp : p ∈ sourcePrimeLogGridAxis δ j) : 0 < p := by
  have hp' := (mem_sourcePrimeLogGridAxis_iff_exp δ j p).mp hp
  have hpos : (0 : ℝ) < p := (Real.exp_pos _).trans_le hp'.1
  exact_mod_cast hpos

theorem mem_sourcePrimeLogGridAxis_iff_log (δ : ℝ) (j p : ℕ) (hp : 0 < p) :
    p ∈ sourcePrimeLogGridAxis δ j ↔
      sourcePrimeLogGridLower δ j ≤ Real.log (p : ℝ) ∧
        Real.log (p : ℝ) < sourcePrimeLogGridUpper δ j := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  rw [mem_sourcePrimeLogGridAxis_iff_exp]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h.1
    · simpa only [Real.log_exp] using Real.log_lt_log hpr h.2
  · intro h
    refine ⟨?_, ?_⟩
    · simpa only [Real.exp_log hpr] using Real.exp_le_exp.mpr h.1
    · simpa only [Real.exp_log hpr] using Real.exp_lt_exp.mpr h.2

theorem sourcePrimeLogGridIndex_mem (δ : ℝ) (hδ : 0 < δ) (p : ℕ) (hp : 0 < p) :
    p ∈ sourcePrimeLogGridAxis δ (sourcePrimeLogGridIndex δ p) := by
  apply (mem_sourcePrimeLogGridAxis_iff_log δ _ p hp).mpr
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
  have hf := (Nat.floor_eq_iff (div_nonneg hlog hδ.le)).mp
    (rfl : Nat.floor (Real.log (p : ℝ) / δ) = sourcePrimeLogGridIndex δ p)
  constructor
  · exact (le_div_iff₀ hδ).mp hf.1
  · simpa only [sourcePrimeLogGridUpper, sourcePrimeLogGridIndex, Nat.cast_add, Nat.cast_one] using
      (div_lt_iff₀ hδ).mp hf.2

theorem sourcePrimeLogGridIndex_eq_of_mem (δ : ℝ) (hδ : 0 < δ) (j p : ℕ)
    (hp : p ∈ sourcePrimeLogGridAxis δ j) : sourcePrimeLogGridIndex δ p = j := by
  have hpos := sourcePrimeLogGridAxis_mem_pos δ j p hp
  obtain ⟨hlo, hhi⟩ := (mem_sourcePrimeLogGridAxis_iff_log δ j p hpos).mp hp
  apply (Nat.floor_eq_iff (div_nonneg (Real.log_natCast_nonneg p) hδ.le)).mpr
  refine ⟨(le_div_iff₀ hδ).mpr hlo, (div_lt_iff₀ hδ).mpr ?_⟩
  simpa only [sourcePrimeLogGridUpper, Nat.cast_add, Nat.cast_one] using hhi

theorem sourcePrimeLogGridAxis_disjoint (δ : ℝ) (hδ : 0 < δ) (i j : ℕ) (hij : i ≠ j) :
    Disjoint (sourcePrimeLogGridAxis δ i) (sourcePrimeLogGridAxis δ j) := by
  apply Finset.disjoint_left.mpr
  intro p hpi hpj
  exact hij ((sourcePrimeLogGridIndex_eq_of_mem δ hδ i p hpi).symm.trans
    (sourcePrimeLogGridIndex_eq_of_mem δ hδ j p hpj))

theorem sourcePrimeLogGridUpperNat_lt_exp (δ : ℝ) (j : ℕ) :
    (sourcePrimeLogGridUpperNat δ j : ℝ) < Real.exp (sourcePrimeLogGridUpper δ j) := by
  apply Nat.lt_ceil.mp
  have hpos : 0 < Nat.ceil (Real.exp (sourcePrimeLogGridUpper δ j)) :=
    Nat.ceil_pos.mpr (Real.exp_pos _)
  unfold sourcePrimeLogGridUpperNat
  omega

theorem sourcePrimeLogGridUpperNat_le_exp_mul (δ : ℝ) (j p : ℕ)
    (hp : p ∈ sourcePrimeLogGridAxis δ j) :
    (sourcePrimeLogGridUpperNat δ j : ℝ) ≤ Real.exp δ * (p : ℝ) := by
  have hlo := (mem_sourcePrimeLogGridAxis_iff_exp δ j p).mp hp
  have hexp : Real.exp (sourcePrimeLogGridUpper δ j) =
      Real.exp δ * Real.exp (sourcePrimeLogGridLower δ j) := by
    rw [← Real.exp_add]
    congr 1
    simp only [sourcePrimeLogGridUpper, sourcePrimeLogGridLower, Nat.cast_add, Nat.cast_one]
    ring
  exact ((sourcePrimeLogGridUpperNat_lt_exp δ j).le.trans_eq hexp).trans
    (mul_le_mul_of_nonneg_left hlo.1 (Real.exp_pos δ).le)

def sourcePrimeLogGridStep (N D : ℕ) : ℝ := 1 / (Real.log (N : ℝ)) ^ D

def sourcePrimeLogGridMaxIndex (N D : ℕ) : ℕ := Nat.ceil ((Real.log (N : ℝ)) ^ (D + 1))

def sourcePrimeLogGridIndices (N D : ℕ) : Finset ℕ :=
  Finset.range (sourcePrimeLogGridMaxIndex N D + 1)

def sourcePrimeLogGridPrimeAxis (N D j : ℕ) : Finset ℕ :=
  (sourcePrimeLogGridAxis (sourcePrimeLogGridStep N D) j).filter Nat.Prime

theorem sourcePrimeLogGridStep_pos (N D : ℕ) (hN : 2 ≤ N) :
    0 < sourcePrimeLogGridStep N D := by
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  exact one_div_pos.mpr (pow_pos hL D)

theorem sourcePrimeLogGridIndex_le_max (N D p : ℕ) (hN : 2 ≤ N)
    (hp : 0 < p) (hpN : p ≤ N) :
    sourcePrimeLogGridIndex (sourcePrimeLogGridStep N D) p ≤ sourcePrimeLogGridMaxIndex N D := by
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlog : Real.log (p : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hpN)
  have hquot : Real.log (p : ℝ) / sourcePrimeLogGridStep N D ≤ (Real.log (N : ℝ))^(D+1) := by
    simp only [sourcePrimeLogGridStep, div_div_eq_mul_div, div_one]
    calc
      _ ≤ Real.log (N : ℝ) * (Real.log (N : ℝ))^D :=
        mul_le_mul_of_nonneg_right hlog (pow_nonneg hL.le D)
      _ = _ := by rw [pow_succ]; ring
  exact (Nat.floor_mono hquot).trans (Nat.floor_le_ceil _)

theorem sourcePrimeLogGrid_prime_cover (N D p : ℕ) (hN : 2 ≤ N)
    (hp : p.Prime) (hpN : p ≤ N) :
    sourcePrimeLogGridIndex (sourcePrimeLogGridStep N D) p ∈ sourcePrimeLogGridIndices N D ∧
      p ∈ sourcePrimeLogGridPrimeAxis N D
        (sourcePrimeLogGridIndex (sourcePrimeLogGridStep N D) p) := by
  refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
    (sourcePrimeLogGridIndex_le_max N D p hN hp.pos hpN)), ?_⟩
  exact Finset.mem_filter.mpr
    ⟨sourcePrimeLogGridIndex_mem _ (sourcePrimeLogGridStep_pos N D hN) p hp.pos, hp⟩

theorem sourcePrimeLogGrid_axis_card_le (N D : ℕ) (hL : 1 ≤ Real.log (N : ℝ)) :
    ((sourcePrimeLogGridIndices N D).card : ℝ) ≤ 3 * (Real.log (N : ℝ)) ^ (D+1) := by
  have hpow : 1 ≤ (Real.log (N : ℝ)) ^ (D+1) := one_le_pow₀ hL
  have hceil := (Nat.ceil_lt_add_one (pow_nonneg (by linarith : 0 ≤ Real.log (N : ℝ)) (D+1))).le
  simp only [sourcePrimeLogGridIndices, Finset.card_range, sourcePrimeLogGridMaxIndex,
    Nat.cast_add, Nat.cast_one]
  linarith

def sourcePrimeLogGridTupleIndices (N D k : ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset (fun _ : Fin k => sourcePrimeLogGridIndices N D)

theorem sourcePrimeLogGrid_tuple_card (N D k : ℕ) :
    (sourcePrimeLogGridTupleIndices N D k).card = (sourcePrimeLogGridIndices N D).card ^ k := by
  simp only [sourcePrimeLogGridTupleIndices, Fintype.card_piFinset, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem sourcePrimeLogGrid_tuple_card_le (N D k : ℕ) (hL : 1 ≤ Real.log (N : ℝ)) :
    ((sourcePrimeLogGridTupleIndices N D k).card : ℝ) ≤
      3^k * (Real.log (N : ℝ)) ^ ((D+1)*k) := by
  rw [sourcePrimeLogGrid_tuple_card, Nat.cast_pow]
  calc
    _ ≤ (3 * (Real.log (N : ℝ)) ^ (D+1))^k :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (sourcePrimeLogGrid_axis_card_le N D hL) k
    _ = _ := by rw [mul_pow, ← pow_mul]

theorem sourcePrimeLogGrid_tuple_card_le_seven (N D k : ℕ)
    (hk : k ≤ 7) (hL : 1 ≤ Real.log (N : ℝ)) :
    ((sourcePrimeLogGridTupleIndices N D k).card : ℝ) ≤
      2187 * (Real.log (N : ℝ)) ^ ((D+1)*k) := by
  have hthree : (3 : ℝ)^k ≤ 2187 := by
    calc
      _ ≤ (3 : ℝ)^7 := pow_le_pow_right₀ (by norm_num) hk
      _ = _ := by norm_num
  exact (sourcePrimeLogGrid_tuple_card_le N D k hL).trans
    (mul_le_mul_of_nonneg_right hthree (pow_nonneg (by linarith) _))

theorem sourcePrimeLogGrid_tuple_cover_unique {k : ℕ} (N D : ℕ) (hN : 2 ≤ N)
    (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (hpN : ∀ i, p i ≤ N) :
    ∃! t : Fin k → ℕ, t ∈ sourcePrimeLogGridTupleIndices N D k ∧
      ∀ i, p i ∈ sourcePrimeLogGridPrimeAxis N D (t i) := by
  let t := fun i => sourcePrimeLogGridIndex (sourcePrimeLogGridStep N D) (p i)
  refine ⟨t, ⟨Fintype.mem_piFinset.mpr (fun i =>
    (sourcePrimeLogGrid_prime_cover N D (p i) hN (hp i) (hpN i)).1),
    fun i => (sourcePrimeLogGrid_prime_cover N D (p i) hN (hp i) (hpN i)).2⟩, ?_⟩
  intro u hu
  funext i
  exact (sourcePrimeLogGridIndex_eq_of_mem _ (sourcePrimeLogGridStep_pos N D hN)
    (u i) (p i) (Finset.mem_filter.mp (hu.2 i)).1).symm

theorem sourcePrimeLogGrid_product_upper_le {k : ℕ} (δ : ℝ) (t p : Fin k → ℕ)
    (hp : ∀ i, p i ∈ sourcePrimeLogGridAxis δ (t i)) :
    ((∏ i, sourcePrimeLogGridUpperNat δ (t i) : ℕ) : ℝ) ≤
      Real.exp ((k : ℝ) * δ) * ((∏ i, p i : ℕ) : ℝ) := by
  calc
    _ = ∏ i, (sourcePrimeLogGridUpperNat δ (t i) : ℝ) := by rw [Nat.cast_prod]
    _ ≤ ∏ i, (Real.exp δ * (p i : ℝ)) := Finset.prod_le_prod₀
      (fun i hi => Nat.cast_nonneg _) (fun i hi => sourcePrimeLogGridUpperNat_le_exp_mul δ (t i) (p i) (hp i))
    _ = Real.exp ((k : ℝ) * δ) * ((∏ i, p i : ℕ) : ℝ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_nat_mul, Nat.cast_prod]

end GoldbachChowla
