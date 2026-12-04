import Fractional.IntervalMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Unit error in counting any fixed residue in an actual integer interval.
`Fractional.IntervalMod` is an unchanged copy of Mathlib's
`Mathlib/Data/Int/CardIntervalMod.lean`; its copyright header is retained.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.PublicSupplement.Fractional

theorem integer_interval_residue_error (a b v : ℤ) (q : ℕ)
    (hab : a ≤ b) (hq : 0 < q) :
    |((Finset.Ico a b).filter (fun t => t ≡ v [ZMOD (q : ℤ)])).card -
      ((b : ℝ)-a)/(q : ℝ)| ≤ 1 := by
  have hqr : (0 : ℚ) < q := by exact_mod_cast hq
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  let x : ℚ := (a-v)/(q : ℚ)
  let y : ℚ := (b-v)/(q : ℚ)
  have hxy : x ≤ y := by
    apply div_le_div_of_nonneg_right _ hqr.le
    exact_mod_cast sub_le_sub_right hab v
  have hceil : ⌈x⌉ ≤ ⌈y⌉ := Int.ceil_mono hxy
  have hc := Int.Ico_filter_modEq_card a b hqz v
  have hcount : (((Finset.Ico a b).filter (fun t => t ≡ v [ZMOD (q : ℤ)])).card : ℤ) =
      ⌈y⌉-⌈x⌉ := by
    simp only [Int.cast_natCast] at hc
    change _ = max (⌈y⌉-⌈x⌉) 0 at hc
    rw [max_eq_left (sub_nonneg.mpr hceil)] at hc
    exact hc
  have hrat : |(((Finset.Ico a b).filter (fun t => t ≡ v [ZMOD (q : ℤ)])).card : ℚ) -
      ((b : ℚ)-a)/(q : ℚ)| ≤ 1 := by
    have hc' : (((Finset.Ico a b).filter (fun t => t ≡ v [ZMOD (q : ℤ)])).card : ℚ) =
        (⌈y⌉ : ℚ)-(⌈x⌉ : ℚ) := by exact_mod_cast hcount
    have hx := Int.le_ceil x
    have hx' := Int.ceil_lt_add_one x
    have hy := Int.le_ceil y
    have hy' := Int.ceil_lt_add_one y
    have hdiff : y-x = ((b : ℚ)-a)/(q : ℚ) := by dsimp [x,y]; ring
    rw [hc', ← hdiff, abs_le]
    constructor <;> linarith
  exact_mod_cast hrat

theorem integer_interval_zmod_residue_error (a b : ℤ) (q : ℕ) [NeZero q]
    (v : ZMod q) (hab : a ≤ b) :
    |(((Finset.Ico a b).filter (fun t : ℤ => (t : ZMod q) = v)).card : ℝ) -
      ((b : ℝ)-a)/(q : ℝ)| ≤ 1 := by
  have h := integer_interval_residue_error a b (v.val : ℤ) q hab (Nat.pos_of_ne_zero (NeZero.ne q))
  have hf : (Finset.Ico a b).filter (fun t => t ≡ (v.val : ℤ) [ZMOD (q : ℤ)]) =
      (Finset.Ico a b).filter (fun t : ℤ => (t : ZMod q) = v) := by
    ext t
    simp only [Finset.mem_filter]
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
  rwa [hf] at h

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.integer_interval_residue_error
#print axioms GoldbachChowla.PublicSupplement.Fractional.integer_interval_zmod_residue_error
