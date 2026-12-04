import TypeIIDefects.ActualTypeII

/-! Transfer a bound for the original signed sum to its residual only after
separately controlling the model sum. A residual may be dense; none of the
original-source support theorems is applied to it here. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.TypeIIDefects

def modelTypeIIBox (N V : ℕ) (ps ds vs : Finset ℕ) (model : ℕ → ℕ → ℝ) : ℝ :=
  (∑ p ∈ ps, Real.log (p : ℝ) * modelTypeIIInner V ds vs (model p)) /
    Real.log (N : ℝ)

def residualTypeIIBox (s : Shell) (N V : ℕ) (ps ds vs : Finset ℕ)
    (model : ℕ → ℕ → ℝ) : ℝ :=
  (∑ p ∈ ps, Real.log (p : ℝ) * residualTypeIIInner s N p V ds vs (model p)) /
    Real.log (N : ℝ)

theorem actualSignedTypeIIBox_model_residual (s : Shell) (N V : ℕ)
    (ps ds vs : Finset ℕ) (model : ℕ → ℕ → ℝ) :
    actualSignedTypeIIBox s N V ps ds vs =
      modelTypeIIBox N V ps ds vs model + residualTypeIIBox s N V ps ds vs model := by
  unfold actualSignedTypeIIBox modelTypeIIBox residualTypeIIBox
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  rw [actualSignedTypeIIInner_model_residual s N p V ds vs (model p)]
  ring

theorem residualTypeIIBox_abs_le_original_add_model (s : Shell) (N V : ℕ)
    (ps ds vs : Finset ℕ) (model : ℕ → ℕ → ℝ) :
    |residualTypeIIBox s N V ps ds vs model| ≤
      |actualSignedTypeIIBox s N V ps ds vs| + |modelTypeIIBox N V ps ds vs model| := by
  have h := actualSignedTypeIIBox_model_residual s N V ps ds vs model
  have heq : residualTypeIIBox s N V ps ds vs model =
      actualSignedTypeIIBox s N V ps ds vs - modelTypeIIBox N V ps ds vs model := by linarith
  rw [heq]
  exact abs_sub _ _

/-- First bound the original sum; then subtract a separately controlled model.
No sparsity statement for the residual is used or asserted. -/
theorem residualTypeIIBox_le_of_original_and_model (s : Shell) (N V : ℕ)
    (ps ds vs : Finset ℕ) (model : ℕ → ℕ → ℝ) (B E : ℝ)
    (horiginal : actualSignedTypeIIBox s N V ps ds vs ≤ B)
    (hmodel : |modelTypeIIBox N V ps ds vs model| ≤ E) :
    residualTypeIIBox s N V ps ds vs model ≤ B + E := by
  have heq := actualSignedTypeIIBox_model_residual s N V ps ds vs model
  have hm := (neg_le_abs (modelTypeIIBox N V ps ds vs model)).trans hmodel
  linarith

theorem residualTypeIIBox_abs_le_of_original_and_model (s : Shell) (N V : ℕ)
    (ps ds vs : Finset ℕ) (model : ℕ → ℕ → ℝ) (B E : ℝ)
    (horiginal : |actualSignedTypeIIBox s N V ps ds vs| ≤ B)
    (hmodel : |modelTypeIIBox N V ps ds vs model| ≤ E) :
    |residualTypeIIBox s N V ps ds vs model| ≤ B + E :=
  (residualTypeIIBox_abs_le_original_add_model s N V ps ds vs model).trans
    (add_le_add horiginal hmodel)

#print axioms actualSignedTypeIIBox_model_residual
#print axioms residualTypeIIBox_le_of_original_and_model

end GoldbachChowla.TypeIIDefects
