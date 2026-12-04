import Fractional.Marking
import Fractional.QuadratureData

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section

namespace GoldbachChowla.PublicSupplement.Fractional

theorem tightNodeQ_le_cutoff {i : ℕ} (hi : i ≤ 64) : tightNodeQ i ≤ tightCutoffQ := by
  have hiq : (i : ℚ) ≤ 64 := by exact_mod_cast hi
  norm_num [tightNodeQ, tightCutoffQ, nodeNumerator]
  linarith

theorem tightValueQ_nonneg {i : ℕ} (hi : i ≤ 64) : 0 ≤ tightValueQ i := by
  have hiq : (i : ℚ) ≤ 64 := by exact_mod_cast hi
  rw [tightValueQ_linear]
  positivity

theorem tight_node_hingeWeight {i : ℕ} (hi : i ≤ 64) :
    hingeWeight (tightCutoffQ : ℝ) (tightNodeQ i : ℝ) = (tightValueQ i : ℝ) := by
  have hn : (tightNodeQ i : ℝ) ≤ (tightCutoffQ : ℝ) := by
    exact_mod_cast (tightNodeQ_le_cutoff hi)
  unfold hingeWeight
  rw [max_eq_right (sub_nonneg.mpr hn)]
  unfold tightValueQ
  push_cast
  rfl

#print axioms tight_node_hingeWeight

end GoldbachChowla.PublicSupplement.Fractional
