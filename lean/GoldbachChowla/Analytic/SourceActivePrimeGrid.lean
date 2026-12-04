import GoldbachChowla.Analytic.SourcePrimeLogGridGeometry
import GoldbachChowla.Analytic.SourceActualTupleSum
import GoldbachChowla.Analytic.SourcePrimeCellPadding
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform containing rectangles for the actual nonzero composite
source tuples.  Roughness and the literal shell produce the power saving;
the moving grid supplies its true integer endpoints.  The final geometry
is proved eventually, rather than supplied as a distribution premise. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Classical Topology

namespace GoldbachChowla

def sourceActualPrimeLogGridActive (s : Shell) (N D r : ℕ) (t : Fin (r+1) → ℕ) : Prop :=
  ∃ v : Fin (r+1) → ℕ,
    (⟨r+1, v⟩ : Σ k : ℕ, Fin k → ℕ) ∈ unprojectedCompositePrimeTuples s N ∧
      ∀ i, v i ∈ sourcePrimeLogGridAxis (sourcePrimeLogGridStep N D) (t i)

def sourceActualPrimeLogGridBoxes (s : Shell) (N D r : ℕ) : Finset (Fin (r+1) → ℕ) :=
  (sourcePrimeLogGridTupleIndices N D (r+1)).filter (sourceActualPrimeLogGridActive s N D r)

theorem sourceActualPrimeLogGridActive_dimension (s : Shell) (N D r : ℕ)
    (t : Fin (r+1) → ℕ) (ht : sourceActualPrimeLogGridActive s N D r t) :
    2 ≤ r ∧ r ≤ 6 := by
  obtain ⟨v, hv, haxes⟩ := ht
  have hlen := unprojectedCompositePrimeTuples_length_range s N ⟨r+1,v⟩ hv
  change 3 ≤ r+1 ∧ r+1 ≤ 7 at hlen
  omega

theorem sourceActualPrimeLogGridBoxes_card_le (s : Shell) (N D r : ℕ)
    (hr : r+1 ≤ 7) (hL : 1 ≤ Real.log (N : ℝ)) :
    ((sourceActualPrimeLogGridBoxes s N D r).card : ℝ) ≤
      2187*(Real.log (N : ℝ))^((D+1)*(r+1)) := by
  have hcard : (sourceActualPrimeLogGridBoxes s N D r).card ≤
      (sourcePrimeLogGridTupleIndices N D (r+1)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  exact (show ((sourceActualPrimeLogGridBoxes s N D r).card : ℝ) ≤
    ((sourcePrimeLogGridTupleIndices N D (r+1)).card : ℝ) by exact_mod_cast hcard).trans
      (sourcePrimeLogGrid_tuple_card_le_seven N D (r+1) hr hL)

structure SourcePrimeLogGridRectangleBounds (N Na U a b : ℕ) : Prop where
  left_pos : 0 < Na
  right_pos : 0 < U
  axis_order : a ≤ b
  axis_upper : b ≤ U
  right_power_lower : (N : ℝ)^(1/64 : ℝ) ≤ U
  product_upper : Na*U ≤ 2*N
  sqrt_product : Real.sqrt (Na : ℝ)*Real.sqrt U ≤ 2*Real.sqrt N
  sqrt_sum : Real.sqrt (Na : ℝ)+Real.sqrt U ≤ 2*(N : ℝ)^(1/2-1/64 : ℝ)

theorem sourceActualPrimeLogGrid_cover {r : ℕ} (s : Shell) (N D : ℕ) (hN : 2 ≤ N)
    (v : Fin (r+1) → ℕ)
    (hv : (⟨r+1, v⟩ : Σ k : ℕ, Fin k → ℕ) ∈ unprojectedCompositePrimeTuples s N) :
    ∃! t : Fin (r+1) → ℕ, t ∈ sourceActualPrimeLogGridBoxes s N D r ∧
      ∀ i, v i ∈ sourcePrimeLogGridAxis (sourcePrimeLogGridStep N D) (t i) := by
  obtain ⟨t, ⟨ht, hvt⟩, huniq⟩ := sourcePrimeLogGrid_tuple_cover_unique N D hN v
    (unprojectedCompositePrimeTuples_prime s N ⟨r+1,v⟩ hv)
    (unprojectedCompositePrimeTuples_factor_le_target s N ⟨r+1,v⟩ hv)
  have haxes : ∀ i, v i ∈ sourcePrimeLogGridAxis (sourcePrimeLogGridStep N D) (t i) :=
    fun i => (Finset.mem_filter.mp (hvt i)).1
  refine ⟨t, ⟨Finset.mem_filter.mpr ⟨ht, ⟨v, hv, haxes⟩⟩, haxes⟩, ?_⟩
  intro u hu
  exact huniq u ⟨(Finset.mem_filter.mp hu.1).1, fun i =>
    Finset.mem_filter.mpr ⟨hu.2 i, unprojectedCompositePrimeTuples_prime s N ⟨r+1,v⟩ hv i⟩⟩

theorem sourceActualPrimeTuple_factor_lower_eventually (s : Shell) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, ∀ v : Fin (r+1) → ℕ,
      (⟨r+1, v⟩ : Σ k : ℕ, Fin k → ℕ) ∈ unprojectedCompositePrimeTuples s N →
      ∀ i, (N : ℝ)^(1/16 : ℝ) ≤ v i := by
  filter_upwards [sourceShell_log_ratio_bounds_eventually s (1/2) (by norm_num),
    eventually_ge_atTop (2 : ℕ)] with N hratio hN
  intro r v hv i
  have hp : (v i).Prime := unprojectedCompositePrimeTuples_prime s N ⟨r+1,v⟩ hv i
  have hLoss : unprojectedCompositeLoss s N (∏ j, v j) ≠ 0 :=
    (Finset.mem_filter.mp
      (unprojectedCompositePrimeTuples_product_mem s N ⟨r+1,v⟩ hv)).2
  have hJ : shellMem s N (∏ j, v j) :=
    (unprojectedCompositeLoss_nonzero_support s N (∏ j, v j) hLoss).1.1
  obtain ⟨hLn, hratioLo, hratioHi⟩ := hratio (∏ j, v j) hJ
  have hLN : 0 < Real.log (N : ℝ) := Real.log_pos
    (by exact_mod_cast (show 1 < N by omega))
  have hnlog : (1/2 : ℝ)*Real.log N < Real.log ((∏ j, v j : ℕ) : ℝ) := by
    have h := (lt_div_iff₀ hLN).mp hratioLo
    linarith
  have hcoord : (1/8 : ℝ) < Real.log (v i : ℝ) / Real.log ((∏ j, v j : ℕ) : ℝ) :=
    unprojectedCompositePrimeTuples_coordinates_gt_eighth s N ⟨r+1,v⟩ hv i
  have hplog : (1/16 : ℝ)*Real.log N ≤ Real.log (v i : ℝ) := by
    have h := (lt_div_iff₀ hLn).mp hcoord
    nlinarith
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpp : (0 : ℝ) < v i := by exact_mod_cast hp.pos
  have he := Real.exp_le_exp.mpr hplog
  simpa only [Real.exp_log hpp, Real.rpow_def_of_pos hNp, mul_comm] using he

theorem sourcePrimeLogGrid_total_width_eventually (D : ℕ) (hD : 0 < D) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, k ≤ 7 →
      (k : ℝ) * sourcePrimeLogGridStep N D ≤ Real.log 2 := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun N : ℕ => (Real.log (N : ℝ))^D) atTop atTop :=
    (tendsto_pow_atTop (α := ℝ) hD.ne').comp hlog
  filter_upwards [hpow.eventually_ge_atTop (7/Real.log 2),
    hlog.eventually_gt_atTop 0] with N hlarge hL
  intro k hk
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hLp : 0 < (Real.log (N : ℝ))^D := pow_pos hL D
  have hbudget : (7 : ℝ)/(Real.log (N : ℝ))^D ≤ Real.log 2 := by
    apply (div_le_iff₀ hLp).mpr
    have h := (div_le_iff₀ hlog2).mp hlarge
    nlinarith
  calc
    _ ≤ 7*sourcePrimeLogGridStep N D := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hk) (one_div_pos.mpr hLp).le
    _ = 7/(Real.log (N : ℝ))^D := by unfold sourcePrimeLogGridStep; ring
    _ ≤ _ := hbudget

theorem sourcePrimeLogGrid_power_bounds (N Na U : ℕ) (hN : 1 ≤ N)
    (hprod : Na*U ≤ 2*N)
    (hNa : (N : ℝ)^(1/16 : ℝ) ≤ Na) (hU : (N : ℝ)^(1/16 : ℝ) ≤ U)
    (hlarge : (2 : ℝ) ≤ (N : ℝ)^(1/32 : ℝ)) :
    (N : ℝ)^(1/64 : ℝ) ≤ U ∧
      Real.sqrt (Na : ℝ)*Real.sqrt U ≤ 2*Real.sqrt N ∧
      Real.sqrt (Na : ℝ)+Real.sqrt U ≤ 2*(N : ℝ)^(1/2-1/64 : ℝ) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsmall : 0 < (N : ℝ)^(1/16 : ℝ) := Real.rpow_pos_of_pos hNp _
  have hprodR : (Na : ℝ)*U ≤ 2*N := by exact_mod_cast hprod
  have hpower : (N : ℝ)^(15/16 : ℝ)*(N : ℝ)^(1/16 : ℝ) = N := by
    rw [← Real.rpow_add hNp]
    norm_num
  have hpower' : (N : ℝ)^(1/32 : ℝ)*(N : ℝ)^(15/16 : ℝ) =
      (N : ℝ)^(31/32 : ℝ) := by
    rw [← Real.rpow_add hNp]
    norm_num
  have hleft : (Na : ℝ) ≤ 2*(N : ℝ)^(15/16 : ℝ) := by
    apply le_of_mul_le_mul_right (a := (N : ℝ)^(1/16 : ℝ)) _ hsmall
    calc
      _ ≤ (Na : ℝ)*U := mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg _)
      _ ≤ 2*N := hprodR
      _ = _ := by rw [mul_assoc, hpower]
  have hright : (U : ℝ) ≤ 2*(N : ℝ)^(15/16 : ℝ) := by
    apply le_of_mul_le_mul_right (a := (N : ℝ)^(1/16 : ℝ)) _ hsmall
    calc
      _ ≤ (U : ℝ)*Na := mul_le_mul_of_nonneg_left hNa (Nat.cast_nonneg _)
      _ ≤ 2*N := by simpa only [mul_comm] using hprodR
      _ = _ := by rw [mul_assoc, hpower]
  have hcoefficient : 2*(N : ℝ)^(15/16 : ℝ) ≤ (N : ℝ)^(31/32 : ℝ) :=
    (mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hNp.le _)).trans_eq hpower'
  have hsqrtPower : Real.sqrt ((N : ℝ)^(31/32 : ℝ)) =
      (N : ℝ)^(1/2-1/64 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNp.le]
    norm_num
  refine ⟨(Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1/64 : ℝ) ≤ 1/16)).trans hU,
    ?_, ?_⟩
  · calc
      _ = Real.sqrt ((Na : ℝ)*U) := (Real.sqrt_mul (Nat.cast_nonneg Na) U).symm
      _ ≤ Real.sqrt (2*(N : ℝ)) := Real.sqrt_le_sqrt hprodR
      _ = Real.sqrt (2 : ℝ)*Real.sqrt N := Real.sqrt_mul (by norm_num) _
      _ ≤ 2*Real.sqrt N := mul_le_mul_of_nonneg_right
        (by norm_num [Real.sqrt_le_iff] : Real.sqrt (2 : ℝ) ≤ 2) (Real.sqrt_nonneg _)
  · have ha := Real.sqrt_le_sqrt (hleft.trans hcoefficient)
    have hb := Real.sqrt_le_sqrt (hright.trans hcoefficient)
    rw [hsqrtPower] at ha hb
    linarith

theorem sourceActualPrimeLogGrid_rectangle_geometry_eventually (s : Shell) (D : ℕ)
    (hD : 0 < D) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, ∀ t : Fin (r+1) → ℕ,
      sourceActualPrimeLogGridActive s N D r t →
      SourcePrimeLogGridRectangleBounds N
        (sourcePrimeLogGridGroupedUpper (sourcePrimeLogGridStep N D) t)
        (sourcePrimeLogGridLastUpper (sourcePrimeLogGridStep N D) t)
        (sourcePrimeLogGridLowerNat (sourcePrimeLogGridStep N D) (t (Fin.last r)))
        (sourcePrimeLogGridUpperNat (sourcePrimeLogGridStep N D) (t (Fin.last r))) := by
  have hlarge : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ)^(1/32 : ℝ) :=
    ((_root_.tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/32)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [sourceActualPrimeTuple_factor_lower_eventually s,
    sourcePrimeLogGrid_total_width_eventually D hD, hlarge,
    eventually_ge_atTop (2 : ℕ)] with N hrough hwidth hbig hN
  intro r t hactive
  obtain ⟨v, hv, haxes⟩ := hactive
  have hlen := unprojectedCompositePrimeTuples_length_range s N ⟨r+1,v⟩ hv
  have hr : 0 < r := by change 3 ≤ r+1 ∧ r+1 ≤ 7 at hlen; omega
  have hfull : r+1 ≤ 7 := by change 3 ≤ r+1 ∧ r+1 ≤ 7 at hlen; omega
  have hproduct : (∏ i, v i) ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp
    (unprojectedCompositePrimeTuples_product_mem s N ⟨r+1,v⟩ hv)).1).2
  have hNaU := sourcePrimeLogGrid_active_rectangle_product_le _ t v N haxes hproduct
    (hwidth (r+1) hfull)
  have hleft := Finset.mem_Icc.mp (sourcePrimeLogGrid_grouped_mem_window _ t v haxes)
  have hright := Finset.mem_Icc.mp (sourcePrimeLogGrid_last_mem_window _ t v haxes)
  have hU : (N : ℝ)^(1/16 : ℝ) ≤ sourcePrimeLogGridLastUpper (sourcePrimeLogGridStep N D) t :=
    (hrough r v hv (Fin.last r)).trans (by exact_mod_cast hright.2)
  let i₀ : Fin r := ⟨0, hr⟩
  have hdiv : v i₀.castSucc ∣ ∏ i : Fin r, v i.castSucc :=
    Finset.dvd_prod_of_mem (fun i : Fin r => v i.castSucc) (Finset.mem_univ i₀)
  have hfreele : v i₀.castSucc ≤ sourcePrimeLogGridGroupedUpper (sourcePrimeLogGridStep N D) t :=
    (Nat.le_of_dvd hleft.1 hdiv).trans hleft.2
  have hNa : (N : ℝ)^(1/16 : ℝ) ≤ sourcePrimeLogGridGroupedUpper (sourcePrimeLogGridStep N D) t :=
    (hrough r v hv i₀.castSucc).trans (by exact_mod_cast hfreele)
  obtain ⟨hUlow, hS, hT⟩ := sourcePrimeLogGrid_power_bounds N _ _ (by omega) hNaU hNa hU hbig
  have hlast := Finset.mem_Ioc.mp (haxes (Fin.last r))
  exact ⟨by omega, by omega, by omega, le_rfl, hUlow, hNaU, hS, hT⟩

end GoldbachChowla
