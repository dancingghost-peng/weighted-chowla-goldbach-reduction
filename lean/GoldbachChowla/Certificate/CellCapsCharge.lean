import GoldbachChowla.Certificate.CellCaps
import GoldbachChowla.Certificate.CellGeometryChargeDomain
import GoldbachChowla.Weight.PolyhedralDomainMeasurable

/-! The product denominator and upward integer rounding in the actual cell
charge. The geometric cap input is kept separate from these arithmetic steps. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace GoldbachChowla.Certificate

private theorem lower_list_product (n : ℕ) (A : List ℕ) (U : List ℝ)
    (hlen : A.length = U.length)
    (hlo : ∀ i < U.length, (A.getD i 0 : ℝ) ≤ (n : ℝ)*U.getD i 0) :
    (A.prod : ℝ) ≤ (n : ℝ)^U.length*U.prod := by
  induction A generalizing U with
  | nil =>
    have hU : U = [] := List.length_eq_zero_iff.mp hlen.symm
    subst U
    simp
  | cons a A ih =>
    cases U with
    | nil => simp at hlen
    | cons u U =>
      have hlen' : A.length = U.length := by simpa using hlen
      have hhead : (a : ℝ) ≤ (n : ℝ)*u := by simpa using hlo 0 (by simp)
      have htail : ∀ i < U.length,
          (A.getD i 0 : ℝ) ≤ (n : ℝ)*U.getD i 0 := by
        intro i hi
        simpa using hlo (i+1) (by simpa using Nat.succ_lt_succ hi)
      have hprod := ih U hlen' htail
      calc
        ((a :: A).prod : ℝ) = (a : ℝ)*(A.prod : ℝ) := by simp
        _ ≤ ((n : ℝ)*u)*((n : ℝ)^U.length*U.prod) :=
          mul_le_mul hhead hprod (Nat.cast_nonneg A.prod)
            ((Nat.cast_nonneg a).trans hhead)
        _ = (n : ℝ)^(u :: U).length*(u :: U).prod := by
          simp only [List.length_cons, List.prod_cons, pow_succ]
          ring

theorem cellEncloses_product_lower (n : ℕ) (b : CellBounds) (U : List ℝ)
    (hcell : CellEncloses n b U) :
    (b.lows.prod : ℝ) ≤ (n : ℝ)^U.length*U.prod :=
  lower_list_product n b.lows U hcell.lows_length hcell.lower

private theorem positive_real_list_product (U : List ℝ) (hU : ∀ u ∈ U, 0 < u) :
    0 < U.prod := by
  induction U with
  | nil => simp
  | cons u U ih =>
    simpa only [List.prod_cons] using
      mul_pos (hU u (by simp)) (ih (fun v hv => hU v (by simp [hv])))

/-- The actual loss integrand is bounded by the rational expression whose
integral over one mesh cube is rounded upward in `cellCharge`. -/
theorem actualLossIntegrand_le_capped_ratio_of_cap (n : ℕ) (hn : 0 < n)
    (t : List ℕ) (r : ℕ) (x : Fin r → ℝ) (hx : actualDensityDomain r x)
    (hcell : CellEncloses n (cellBounds n t) (projectionVector r x))
    (hprod : 0 < (cellBounds n t).lows.prod)
    (hcap : -5*indexSubsetSum (projectionVector r x) ≤
      (cappedCharge n (cellBounds n t) : ℝ)) :
    actualLossIntegrand r x ≤
      (cappedCharge n (cellBounds n t) : ℝ)*(n : ℝ)^(r+1) /
        (5*((cellBounds n t).lows.prod : ℝ)) := by
  have hL : (0 : ℝ) < (cellBounds n t).lows.prod := by exact_mod_cast hprod
  have hD : (0 : ℝ) < (projectionVector r x).prod :=
    positive_real_list_product _ (projectionVector_positive_on_domain r x hx)
  have hp := cellEncloses_product_lower n (cellBounds n t) (projectionVector r x) hcell
  rw [projectionVector_length] at hp
  have hfrac : ((cellBounds n t).lows.prod : ℝ) / (projectionVector r x).prod ≤
      (n : ℝ)^(r+1) := (div_le_iff₀ hD).mpr hp
  have hneg : 0 ≤ -indexSubsetSum (projectionVector r x) := neg_nonneg.mpr (weight_sign hx.1)
  have hcap' : -indexSubsetSum (projectionVector r x) ≤
      (cappedCharge n (cellBounds n t) : ℝ)/5 := by linarith
  have hmul : -indexSubsetSum (projectionVector r x)*
      (((cellBounds n t).lows.prod : ℝ) / (projectionVector r x).prod) ≤
      ((cappedCharge n (cellBounds n t) : ℝ)/5)*(n : ℝ)^(r+1) :=
    (mul_le_mul_of_nonneg_left hfrac hneg).trans
      (mul_le_mul_of_nonneg_right hcap' (pow_nonneg (Nat.cast_nonneg n) _))
  apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 5) hL)).mpr
  have hmul5 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 5)
  unfold actualLossIntegrand
  rw [if_pos hx]
  convert hmul5 using 1 <;> ring

theorem capped_ratio_le_rounded_charge (n : ℕ) (hn : 0 < n) (t : List ℕ) (r : ℕ)
    (hprod : 0 < (cellBounds n t).lows.prod) :
    (cappedCharge n (cellBounds n t) : ℝ)*(n : ℝ)^(r+1) /
        (5*((cellBounds n t).lows.prod : ℝ)) ≤
      (ceilDiv (scale*n*cappedCharge n (cellBounds n t))
        (5*(cellBounds n t).lows.prod) : ℝ) / scale * (n : ℝ)^r := by
  have hscale : (0 : ℝ) < scale := by norm_num [scale]
  have hL : (0 : ℝ) < (cellBounds n t).lows.prod := by exact_mod_cast hprod
  have hb : 0 < 5*(cellBounds n t).lows.prod := Nat.mul_pos (by decide) hprod
  have hceil := ceilDiv_ratio_bound (scale*n*cappedCharge n (cellBounds n t))
    (5*(cellBounds n t).lows.prod) hb
  have hmul := mul_le_mul_of_nonneg_right hceil
    (div_nonneg (pow_nonneg (Nat.cast_nonneg n) r) hscale.le)
  convert hmul using 1
  · push_cast
    rw [pow_succ]
    field_simp
  · ring

theorem active_cellCharge_eq (n : ℕ) (t : List ℕ) (horder : t.Pairwise (· ≤ ·))
    (hlast : (cellBounds n t).lastLow < (cellBounds n t).lastHigh)
    (hrej : rejected n (cellBounds n t) = false) :
    cellCharge n t = ceilDiv (scale*n*cappedCharge n (cellBounds n t))
      (5*(cellBounds n t).lows.prod) := by
  simp only [cellCharge, horder, not_true_eq_false, not_le.mpr hlast,
    hrej, Bool.false_eq_true, or_self, ↓reduceIte]

theorem actualLossIntegrand_le_active_cellCharge_of_cap (n : ℕ) (hn : 0 < n)
    (t : List ℕ) (r : ℕ) (x : Fin r → ℝ) (hx : actualDensityDomain r x)
    (hcell : CellEncloses n (cellBounds n t) (projectionVector r x))
    (hprod : 0 < (cellBounds n t).lows.prod) (horder : t.Pairwise (· ≤ ·))
    (hlast : (cellBounds n t).lastLow < (cellBounds n t).lastHigh)
    (hrej : rejected n (cellBounds n t) = false)
    (hcap : -5*indexSubsetSum (projectionVector r x) ≤
      (cappedCharge n (cellBounds n t) : ℝ)) :
    actualLossIntegrand r x ≤ (cellCharge n t : ℝ) / scale * (n : ℝ)^r := by
  rw [active_cellCharge_eq n t horder hlast hrej]
  exact (actualLossIntegrand_le_capped_ratio_of_cap n hn t r x hx hcell hprod hcap).trans
    (capped_ratio_le_rounded_charge n hn t r hprod)

/-- This version uses the proved raw-charge and cap theorems. -/
theorem actualLossIntegrand_le_capped_ratio (n : ℕ) (hn : 0 < n)
    (t : List ℕ) (r : ℕ) (x : Fin r → ℝ) (hx : actualDensityDomain r x)
    (hcell : CellEncloses n (cellBounds n t) (projectionVector r x))
    (hprod : 0 < (cellBounds n t).lows.prod) :
    actualLossIntegrand r x ≤
      (cappedCharge n (cellBounds n t) : ℝ)*(n : ℝ)^(r+1) /
        (5*((cellBounds n t).lows.prod : ℝ)) :=
  actualLossIntegrand_le_capped_ratio_of_cap n hn t r x hx hcell hprod
    (actual_projection_cappedCharge_bound n hn t r x hcell hx)

theorem actualLossIntegrand_le_active_cellCharge (n : ℕ) (hn : 0 < n)
    (t : List ℕ) (r : ℕ) (x : Fin r → ℝ) (hx : actualDensityDomain r x)
    (hcell : CellEncloses n (cellBounds n t) (projectionVector r x))
    (hprod : 0 < (cellBounds n t).lows.prod) (horder : t.Pairwise (· ≤ ·))
    (hlast : (cellBounds n t).lastLow < (cellBounds n t).lastHigh)
    (hrej : rejected n (cellBounds n t) = false) :
    actualLossIntegrand r x ≤ (cellCharge n t : ℝ) / scale * (n : ℝ)^r :=
  actualLossIntegrand_le_active_cellCharge_of_cap n hn t r x hx hcell hprod horder hlast hrej
    (actual_projection_cappedCharge_bound n hn t r x hcell hx)

end GoldbachChowla.Certificate
