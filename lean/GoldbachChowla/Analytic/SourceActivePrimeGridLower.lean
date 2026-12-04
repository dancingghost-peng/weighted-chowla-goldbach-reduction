import GoldbachChowla.Analytic.SourceActivePrimeGrid
import GoldbachChowla.Analytic.SourceAffineFaceLocalization

/-! Every prime candidate in an active moving box inherits a power lower
bound from the same box's actual nonzero source witness.  Hence every
choice of pivot leaves an other-coordinate product with a power saving. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Classical Topology

namespace GoldbachChowla

theorem sourcePrimeLogGridStep_le_log_div (N D : ℕ)
    (hL : 32 ≤ Real.log (N : ℝ)) :
    sourcePrimeLogGridStep N D ≤ Real.log N / 32 := by
  have hpow : 1 ≤ (Real.log (N : ℝ))^D := one_le_pow₀ (by linarith : 1 ≤ Real.log (N : ℝ))
  have hstep : sourcePrimeLogGridStep N D ≤ 1 := by
    unfold sourcePrimeLogGridStep
    exact (div_le_one (by positivity)).mpr hpow
  exact hstep.trans ((le_div_iff₀ (by norm_num : (0 : ℝ) < 32)).mpr (by simpa using hL))

theorem sourceActualPrimeLogGrid_candidate_lower_eventually (s : Shell) (D : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, ∀ t : Fin (r+1) → ℕ,
      sourceActualPrimeLogGridActive s N D r t →
      ∀ w : Fin (r+1) → ℕ,
        (∀ i, w i ∈ sourcePrimeLogGridPrimeAxis N D (t i)) →
        ∀ i, (N : ℝ)^(1/32 : ℝ) ≤ w i := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [sourceActualPrimeTuple_factor_lower_eventually s,
    hlog.eventually_ge_atTop 32, eventually_ge_atTop (2 : ℕ)] with N hwitness hL hN
  intro r t hactive w hw i
  obtain ⟨v, hv, hvaxes⟩ := hactive
  have hpr : (w i).Prime := (Finset.mem_filter.mp (hw i)).2
  have hpv : (v i).Prime := unprojectedCompositePrimeTuples_prime s N ⟨r+1,v⟩ hv i
  have hvcell := (mem_sourcePrimeLogGridAxis_iff_log _ (t i) (v i) hpv.pos).mp (hvaxes i)
  have hwcell := (mem_sourcePrimeLogGridAxis_iff_log _ (t i) (w i) hpr.pos).mp
    (Finset.mem_filter.mp (hw i)).1
  have hwidth := sourcePrimeLogGrid_width (sourcePrimeLogGridStep N D) (t i)
  have hstep := sourcePrimeLogGridStep_le_log_div N D hL
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hvlog := Real.log_le_log (Real.rpow_pos_of_pos hNp (1/16 : ℝ))
    (hwitness r v hv i)
  rw [Real.log_rpow hNp] at hvlog
  have hwlog : (1/32 : ℝ)*Real.log N ≤ Real.log (w i : ℝ) := by
    nlinarith
  have he := Real.exp_le_exp.mpr hwlog
  simpa only [Real.exp_log (by exact_mod_cast hpr.pos : (0 : ℝ) < w i),
    Real.rpow_def_of_pos hNp, mul_comm] using he

theorem sourcePrimeTuple_other_product_le_of_factor_lower {r : ℕ} (N : ℕ)
    (hN : 0 < N) (w : Fin (r+1) → ℕ) (j : Fin (r+1))
    (hprod : (∏ i, w i) ≤ N) (hj : (N : ℝ)^(1/32 : ℝ) ≤ w j) :
    ((∏ i, sourceAffineFaceOthers j w i : ℕ) : ℝ) ≤ (N : ℝ)^(31/32 : ℝ) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hsmall : 0 < (N : ℝ)^(1/32 : ℝ) := Real.rpow_pos_of_pos hNp _
  have hsplit : (∏ i, sourceAffineFaceOthers j w i) * w j = ∏ i, w i := by
    have h := sourceAffineFaceTuple_product j (sourceAffineFaceOthers j w) (w j)
    rw [sourceAffineFaceTuple_decompose] at h
    exact h.symm
  have hother : ((∏ i, sourceAffineFaceOthers j w i : ℕ) : ℝ) * w j ≤ N := by
    exact_mod_cast (show (∏ i, sourceAffineFaceOthers j w i) * w j ≤ N by rw [hsplit]; exact hprod)
  have hpower : (N : ℝ)^(31/32 : ℝ)*(N : ℝ)^(1/32 : ℝ) = N := by
    rw [← Real.rpow_add hNp]
    norm_num
  apply le_of_mul_le_mul_right (a := (N : ℝ)^(1/32 : ℝ)) _ hsmall
  calc
    _ ≤ ((∏ i, sourceAffineFaceOthers j w i : ℕ) : ℝ)*w j :=
      mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)
    _ ≤ N := hother
    _ = _ := hpower.symm

theorem sourceActualPrimeLogGrid_candidate_other_product_eventually (s : Shell) (D : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, ∀ t : Fin (r+1) → ℕ,
      sourceActualPrimeLogGridActive s N D r t →
      ∀ w : Fin (r+1) → ℕ,
        (∀ i, w i ∈ sourcePrimeLogGridPrimeAxis N D (t i)) →
        (∏ i, w i) ≤ N → ∀ j : Fin (r+1),
          ((∏ i, sourceAffineFaceOthers j w i : ℕ) : ℝ) ≤ (N : ℝ)^(31/32 : ℝ) := by
  filter_upwards [sourceActualPrimeLogGrid_candidate_lower_eventually s D,
    eventually_ge_atTop (1 : ℕ)] with N hlow hN
  intro r t ht w hw hprod j
  exact sourcePrimeTuple_other_product_le_of_factor_lower N (by omega) w j hprod
    (hlow r t ht w hw j)

theorem sourceActualPrimeLogGrid_candidate_other_product_floor_eventually (s : Shell) (D : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, ∀ t : Fin (r+1) → ℕ,
      sourceActualPrimeLogGridActive s N D r t →
      ∀ w : Fin (r+1) → ℕ,
        (∀ i, w i ∈ sourcePrimeLogGridPrimeAxis N D (t i)) →
        (∏ i, w i) ≤ N → ∀ j : Fin (r+1),
          (∏ i, sourceAffineFaceOthers j w i) ≤ Nat.floor ((N : ℝ)^(31/32 : ℝ)) := by
  filter_upwards [sourceActualPrimeLogGrid_candidate_other_product_eventually s D] with N hN
  intro r t ht w hw hprod j
  exact Nat.le_floor (hN r t ht w hw hprod j)

end GoldbachChowla
