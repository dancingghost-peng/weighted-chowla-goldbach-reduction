import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Fixed logarithmic precision pays the finite common-coefficient pair
count and the retained logarithmic mass correction. -/

set_option autoImplicit false

namespace GoldbachChowla

theorem commonCoefficient_precision_scale (p B0 : ℕ) (L C B : ℝ)
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hB : 0 ≤ B) (hBmax : B ≤ 2 * L ^ B0) :
    let E := C / L ^ (p + B0 + B0 + 2)
    B ^ 2 * E ≤ 12 * C / L ^ (p + 1) ∧
      B ^ 2 * (E + 2 * L * E) ≤ 12 * C / L ^ (p + 1) := by
  let E := C / L ^ (p + B0 + B0 + 2)
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hE : 0 ≤ E := div_nonneg hC (pow_nonneg hLpos.le _)
  have hsq : B ^ 2 ≤ 4 * (L ^ B0) ^ 2 := by
    have hh := mul_le_mul hBmax hBmax hB (by positivity : 0 ≤ 2 * L ^ B0)
    nlinarith only [hh]
  have htotal : B ^ 2 * (E + 2 * L * E) ≤ 12 * C / L ^ (p + 1) := by
    calc
      _ = B ^ 2 * E * (1 + 2 * L) := by ring
      _ ≤ (4 * (L ^ B0) ^ 2) * E * (1 + 2 * L) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hE) (by linarith)
      _ ≤ (4 * (L ^ B0) ^ 2) * E * (3 * L) :=
        mul_le_mul_of_nonneg_left (by linarith : 1 + 2 * L ≤ 3 * L) (by positivity)
      _ = 12 * C / L ^ (p + 1) := by
        dsimp [E]
        simp only [pow_add, pow_succ]
        field_simp [hLpos.ne']
        <;> ring
  refine ⟨?_, htotal⟩
  exact (mul_le_mul_of_nonneg_left (by nlinarith : E ≤ E + 2 * L * E)
    (sq_nonneg B)).trans htotal

end GoldbachChowla
