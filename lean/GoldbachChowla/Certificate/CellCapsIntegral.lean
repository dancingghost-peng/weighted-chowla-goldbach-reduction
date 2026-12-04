import GoldbachChowla.Certificate.CellCapsCharge
import GoldbachChowla.Certificate.CellPartition
import GoldbachChowla.Certificate.FloorCharge
import GoldbachChowla.Certificate.EnumerationAE

/-! Soundness of the actual scaled cell charge for a single active mesh
cube. The factor `n^r` cancels the actual projection-cube volume. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory

namespace GoldbachChowla.Certificate

theorem actualLossIntegrand_le_active_cellCharge_on_cube (n : ℕ) (hn : 0 < n)
    (r : ℕ) (hr : 0 < r) (t : List ℕ) (ht : t.length = r)
    (hprod : 0 < (cellBounds n t).lows.prod) (horder : t.Pairwise (· ≤ ·))
    (hlast : (cellBounds n t).lastLow < (cellBounds n t).lastHigh)
    (hrej : rejected n (cellBounds n t) = false)
    (x : Fin r → ℝ) (hxcube : x ∈ halfOpenProjectionCell n r t) :
    actualLossIntegrand r x ≤ (cellCharge n t : ℝ) / scale * (n : ℝ)^r := by
  by_cases hx : actualDensityDomain r x
  · have hcube := halfOpenProjectionCell_subset_projectionCube n hn r t ht x hxcube
    have htpos : 0 < t.length := by omega
    have hcell := cellBounds_encloses_actual_projection n t r x htpos hcube hx
    exact actualLossIntegrand_le_active_cellCharge n hn t r x hx hcell hprod horder hlast hrej
  · rw [actualLossIntegrand_eq_zero_of_not_domain r x hx]
    apply mul_nonneg
    · exact div_nonneg (Nat.cast_nonneg _) (by norm_num [scale])
    · exact pow_nonneg (Nat.cast_nonneg n) r

/-- A genuine single-cell integral bound for the actual manuscript loss.
The hypotheses are precisely the checker's active-branch guards and a
positive integer denominator; no analytic soundness premise is used. -/
theorem integral_actualLoss_active_cell_le_charge (n : ℕ) (hn : 0 < n)
    (r : ℕ) (hr : 0 < r) (t : List ℕ) (ht : t.length = r)
    (hprod : 0 < (cellBounds n t).lows.prod) (horder : t.Pairwise (· ≤ ·))
    (hlast : (cellBounds n t).lastLow < (cellBounds n t).lastHigh)
    (hrej : rejected n (cellBounds n t) = false) :
    (∫ x in halfOpenProjectionCell n r t, actualLossIntegrand r x) ≤
      (cellCharge n t : ℝ) / scale := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpoint := actualLossIntegrand_le_active_cellCharge_on_cube n hn r hr t ht
    hprod horder hlast hrej
  have hi := integral_halfOpenProjectionCell_le n r t (actualLossIntegrand r)
    (integrable_actualLossIntegrand r) ((cellCharge n t : ℝ)/scale*(n : ℝ)^r) hpoint
  calc
    _ ≤ ((cellCharge n t : ℝ)/scale*(n : ℝ)^r)/(n : ℝ)^r := hi
    _ = (cellCharge n t : ℝ)/scale :=
      mul_div_cancel_right₀ _ (pow_ne_zero r hnR.ne')

/-- The actual floor cell determines every checker guard automatically.
Only its explicit integer budget condition remains. -/
theorem actualLossIntegrand_le_cellCharge_on_cube (n : ℕ) (hn : 8 ≤ n)
    (r : ℕ) (t : List ℕ) (ht : t.length = r)
    (hbudget : t.sum + t.getLastD 0 < n)
    (x : Fin r → ℝ) (hxcube : x ∈ halfOpenProjectionCell n r t) :
    actualLossIntegrand r x ≤ (cellCharge n t : ℝ) / scale * (n : ℝ)^r := by
  have hnpos : 0 < n := by omega
  by_cases hx : actualDensityDomain r x
  · have hfloor := floorPrefix_eq_of_mem_halfOpenProjectionCell n hnpos r t ht x hxcube
    have hb : (floorPrefix n (List.ofFn x)).sum +
        (floorPrefix n (List.ofFn x)).getLastD 0 < n := by rwa [hfloor]
    simpa only [hfloor] using actualLossIntegrand_le_floorCharge n hn r x hx hb
  · rw [actualLossIntegrand_eq_zero_of_not_domain r x hx]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (pow_nonneg (Nat.cast_nonneg n) r)

/-- Soundness of one actual half-open cell, including small-coordinate
cancellation, checker caps, positive denominators, exact volume and ceiling.
There is no charging, enclosure or integrability assumption. -/
theorem integral_actualLoss_cell_le_charge (n : ℕ) (hn : 8 ≤ n)
    (r : ℕ) (t : List ℕ) (ht : t.length = r)
    (hbudget : t.sum + t.getLastD 0 < n) :
    (∫ x in halfOpenProjectionCell n r t, actualLossIntegrand r x) ≤
      (cellCharge n t : ℝ) / scale := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpoint := actualLossIntegrand_le_cellCharge_on_cube n hn r t ht hbudget
  have hi := integral_halfOpenProjectionCell_le n r t (actualLossIntegrand r)
    (integrable_actualLossIntegrand r) ((cellCharge n t : ℝ)/scale*(n : ℝ)^r) hpoint
  calc
    _ ≤ ((cellCharge n t : ℝ)/scale*(n : ℝ)^r)/(n : ℝ)^r := hi
    _ = (cellCharge n t : ℝ)/scale :=
      mul_div_cancel_right₀ _ (pow_ne_zero r hnR.ne')

/-- The strict floor budget fails only on a null mesh, so no fixed-cell
budget or active-branch guard is needed for the almost-everywhere bound. -/
theorem actualLossIntegrand_le_cellCharge_on_cube_ae (n : ℕ) (hn : 8 ≤ n)
    (r : ℕ) (hr : 0 < r) (t : List ℕ) (ht : t.length = r) :
    ∀ᵐ x : Fin r → ℝ, x ∈ halfOpenProjectionCell n r t →
      actualLossIntegrand r x ≤ (cellCharge n t : ℝ) / scale * (n : ℝ)^r := by
  have hnpos : 0 < n := by omega
  filter_upwards [floorPrefix_strict_budget_ae n r hnpos hr] with x hbudget
  intro hxcube
  by_cases hx : actualDensityDomain r x
  · have hfloor := floorPrefix_eq_of_mem_halfOpenProjectionCell n hnpos r t ht x hxcube
    simpa only [hfloor] using actualLossIntegrand_le_floorCharge n hn r x hx (hbudget hx)
  · rw [actualLossIntegrand_eq_zero_of_not_domain r x hx]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (pow_nonneg (Nat.cast_nonneg n) r)

theorem integral_halfOpenProjectionCell_le_of_ae (n r : ℕ) (t : List ℕ)
    (f : (Fin r → ℝ) → ℝ) (hf : Integrable f) (B : ℝ)
    (hB : ∀ᵐ x, x ∈ halfOpenProjectionCell n r t → f x ≤ B) :
    (∫ x in halfOpenProjectionCell n r t, f x) ≤ B/(n : ℝ)^r := by
  have hconst : IntegrableOn (fun _ : Fin r → ℝ => B) (halfOpenProjectionCell n r t) :=
    integrableOn_const (volume_halfOpenProjectionCell_ne_top n r t)
  have hrestrict : ∀ᵐ x ∂volume.restrict (halfOpenProjectionCell n r t), f x ≤ B :=
    (ae_restrict_iff' (measurableSet_halfOpenProjectionCell n r t)).mpr hB
  calc
    _ ≤ ∫ _ in halfOpenProjectionCell n r t, B :=
      integral_mono_ae hf.integrableOn hconst hrestrict
    _ = B/(n : ℝ)^r := by
      rw [setIntegral_const]
      simp only [Measure.real, volume_halfOpenProjectionCell_toReal, smul_eq_mul]
      ring

/-- The actual integer cell charge bounds the actual cell integral for
every correctly sized mesh prefix, including rejected and degenerate cells. -/
theorem integral_actualLoss_cell_le_charge_all (n : ℕ) (hn : 8 ≤ n)
    (r : ℕ) (hr : 0 < r) (t : List ℕ) (ht : t.length = r) :
    (∫ x in halfOpenProjectionCell n r t, actualLossIntegrand r x) ≤
      (cellCharge n t : ℝ) / scale := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hi := integral_halfOpenProjectionCell_le_of_ae n r t (actualLossIntegrand r)
    (integrable_actualLossIntegrand r) ((cellCharge n t : ℝ)/scale*(n : ℝ)^r)
    (actualLossIntegrand_le_cellCharge_on_cube_ae n hn r hr t ht)
  calc
    _ ≤ ((cellCharge n t : ℝ)/scale*(n : ℝ)^r)/(n : ℝ)^r := hi
    _ = (cellCharge n t : ℝ)/scale :=
      mul_div_cancel_right₀ _ (pow_ne_zero r hnR.ne')

end GoldbachChowla.Certificate
