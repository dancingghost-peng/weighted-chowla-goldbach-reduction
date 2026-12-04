import GoldbachChowla.Analytic.SourceRectangularFamilyBV
import GoldbachChowla.Analytic.SourceActivePrimeGrid

/-! The common distribution-error envelope for actual active moving
prime boxes. Its geometry and logarithmic box count are discharged by
the actual source witnesses. Only selecting boxes and bounded scalar
labels remain as defining data in the terminal estimate. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open Filter

namespace GoldbachChowla

def sourceActivePrimeGridGroupedAxes (N D r : ℕ) (t : Fin (r + 1) → ℕ)
    (i : Fin r) : Finset ℕ :=
  sourcePrimeLogGridAxis (sourcePrimeLogGridStep N D) (t i.castSucc)

/-- A single nonnegative error envelope is fixed before any source-prefix
maximum. The prime intervals are the literal moving Ioc windows. -/
def sourceActivePrimeGridCommonError (N D r : ℕ)
    (T : Finset (Fin (r + 1) → ℕ)) (c : (Fin (r + 1) → ℕ) → ℝ)
    (P : (Fin (r + 1) → ℕ) → (Fin r → ℕ) → Prop) (q : ℕ) : ℝ :=
  ∑ t ∈ T, |c t| * sourcePrimeProductPrefixDiscrepancyMax
    (sourceActivePrimeGridGroupedAxes N D r t) (P t) N
    (sourcePrimeLogGridAxis (sourcePrimeLogGridStep N D) (t (Fin.last r)))
    N 0 0 (sourcePrimeLogGridGroupedUpper (sourcePrimeLogGridStep N D) t)
      (sourcePrimeLogGridLastUpper (sourcePrimeLogGridStep N D) t) q

theorem sourceActivePrimeGridCommonError_nonneg (N D r : ℕ)
    (T : Finset (Fin (r + 1) → ℕ)) (c : (Fin (r + 1) → ℕ) → ℝ)
    (P : (Fin (r + 1) → ℕ) → (Fin r → ℕ) → Prop) (q : ℕ) :
    0 ≤ sourceActivePrimeGridCommonError N D r T c P q := by
  apply Finset.sum_nonneg
  intro t ht
  exact mul_nonneg (abs_nonneg _) (sourceRectangularPrefixDiscrepancyMax_nonneg _ _ _ _ _ _ _ _)

theorem sourceActualPrimeLogGrid_subfamily_card_le (s : Shell) (N D r : ℕ)
    (hr : r ∈ Finset.Icc 2 6) (hL : 1 ≤ Real.log (N : ℝ))
    (T : Finset (Fin (r + 1) → ℕ)) (hT : T ⊆ sourceActualPrimeLogGridBoxes s N D r) :
    (T.card : ℝ) ≤ 2187 * (Real.log N)^(7 * (D + 1)) := by
  have hr7 : r + 1 ≤ 7 := by have := (Finset.mem_Icc.mp hr).2; omega
  have hexponent : (D + 1) * (r + 1) ≤ 7 * (D + 1) := by
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (D + 1) hr7
  have hcard : (T.card : ℝ) ≤ (sourceActualPrimeLogGridBoxes s N D r).card := by
    exact_mod_cast Finset.card_le_card hT
  calc
    (T.card : ℝ) ≤ ((sourceActualPrimeLogGridBoxes s N D r).card : ℝ) := hcard
    _ ≤ 2187 * (Real.log N)^((D + 1) * (r + 1)) :=
      sourceActualPrimeLogGridBoxes_card_le s N D r hr7 hL
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hexponent) (by norm_num)

/-- A fixed actual source dimension. There is no supplied rectangle
geometry, logarithmic box-count estimate, SW input or source BV input. -/
theorem sourceActivePrimeGridCommonError_BV_fixed_dimension
    (s : Shell) (r A D : ℕ) (hr : r ∈ Finset.Icc 2 6) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ Q : ℕ, ∀ T : Finset (Fin (r + 1) → ℕ),
      ∀ c : (Fin (r + 1) → ℕ) → ℝ,
      ∀ P : (Fin (r + 1) → ℕ) → (Fin r → ℕ) → Prop,
      (Q : ℝ) ≤ Real.sqrt N / (Real.log N)^(A + 7 * (D + 1) + 10) →
      T ⊆ sourceActualPrimeLogGridBoxes s N D r → (∀ t ∈ T, |c t| ≤ 512) →
      (∑ q ∈ Finset.Icc 1 Q, sourceActivePrimeGridCommonError N D r T c P q) ≤
        C * N / (Real.log N)^A := by
  obtain ⟨C, hC, hfamily⟩ := sourcePrimeRectangleFamily_common_error_BV_nat
    (ι := Fin (r + 1) → ℕ) r A (7 * (D + 1)) 2 (1/64) 512 2187
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨C, hC, ?_⟩
  filter_upwards [hfamily, sourceActualPrimeLogGrid_rectangle_geometry_eventually s D hD,
    hlog.eventually_ge_atTop 1] with N hN hgeometry hL
  intro Q T c P hQ hT hc
  have hcard := sourceActualPrimeLogGrid_subfamily_card_le s N D r hr hL T hT
  have hbound := hN Q T c (sourceActivePrimeGridGroupedAxes N D r) P
    (sourcePrimeLogGridGroupedUpper (sourcePrimeLogGridStep N D))
    (sourcePrimeLogGridLastUpper (sourcePrimeLogGridStep N D))
    (fun t => sourcePrimeLogGridLowerNat (sourcePrimeLogGridStep N D) (t (Fin.last r)))
    (fun t => sourcePrimeLogGridUpperNat (sourcePrimeLogGridStep N D) (t (Fin.last r)))
    hQ hcard hc (by
      intro t ht
      have hactive := (Finset.mem_filter.mp (hT ht)).2
      have hg := hgeometry r t hactive
      exact ⟨hg.left_pos, hg.right_pos, hg.axis_order, hg.axis_upper, hg.right_power_lower,
        hg.product_upper, hg.sqrt_product, hg.sqrt_sum⟩)
  simpa only [sourceActivePrimeGridCommonError, sourcePrimeLogGridAxis] using hbound

/-- All actual source dimensions use one constant and one eventual
threshold. The common error is uniform over every selected good or bad
subfamily and every grouped-axis predicate. -/
theorem sourceActivePrimeGridCommonError_BV (s : Shell) (A D : ℕ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ r : ℕ, r ∈ Finset.Icc 2 6 →
      ∀ Q : ℕ, ∀ T : Finset (Fin (r + 1) → ℕ),
      ∀ c : (Fin (r + 1) → ℕ) → ℝ,
      ∀ P : (Fin (r + 1) → ℕ) → (Fin r → ℕ) → Prop,
      (Q : ℝ) ≤ Real.sqrt N / (Real.log N)^(A + 7 * (D + 1) + 10) →
      T ⊆ sourceActualPrimeLogGridBoxes s N D r → (∀ t ∈ T, |c t| ≤ 512) →
      (∑ q ∈ Finset.Icc 1 Q, sourceActivePrimeGridCommonError N D r T c P q) ≤
        C * N / (Real.log N)^A := by
  have hfixed : ∀ i : Fin 5, ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ Q : ℕ, ∀ T : Finset (Fin (i.val + 2 + 1) → ℕ),
      ∀ c : (Fin (i.val + 2 + 1) → ℕ) → ℝ,
      ∀ P : (Fin (i.val + 2 + 1) → ℕ) → (Fin (i.val + 2) → ℕ) → Prop,
      (Q : ℝ) ≤ Real.sqrt N / (Real.log N)^(A + 7 * (D + 1) + 10) →
      T ⊆ sourceActualPrimeLogGridBoxes s N D (i.val + 2) → (∀ t ∈ T, |c t| ≤ 512) →
      (∑ q ∈ Finset.Icc 1 Q, sourceActivePrimeGridCommonError N D (i.val + 2) T c P q) ≤
        C * N / (Real.log N)^A := by
    intro i
    exact sourceActivePrimeGridCommonError_BV_fixed_dimension s (i.val + 2) A D
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hD
  choose C hC hN using hfixed
  have hAll := (eventually_all_finset (Finset.univ : Finset (Fin 5))).mpr (fun i _ => hN i)
  have hCsum : 0 < ∑ i : Fin 5, C i :=
    Finset.sum_pos (fun i _ => hC i) Finset.univ_nonempty
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨∑ i : Fin 5, C i, hCsum, ?_⟩
  filter_upwards [hAll, hlog.eventually_ge_atTop 1] with N hAll hL
  intro r hr Q T c P hQ hT hc
  let i : Fin 5 := ⟨r - 2, by have := Finset.mem_Icc.mp hr; omega⟩
  have hir : i.val + 2 = r := by
    have := (Finset.mem_Icc.mp hr).1
    dsimp [i]
    omega
  have hi := hAll i (Finset.mem_univ i)
  rw [hir] at hi
  have hbound := hi Q T c P hQ hT hc
  have hcoef : C i ≤ ∑ j : Fin 5, C j :=
    Finset.single_le_sum (fun j _ => (hC j).le) (Finset.mem_univ i)
  refine hbound.trans ?_
  have hweight := mul_le_mul_of_nonneg_right hcoef
    (show 0 ≤ (N : ℝ) / (Real.log N)^A by positivity)
  simpa only [mul_div_assoc] using hweight

end GoldbachChowla
