import GoldbachChowla.Certificate.CellCapsIntegral
import GoldbachChowla.Certificate.StrictSortedFloorCoverage
import GoldbachChowla.Analytic.PrimeLogHarmonicBoxes
import GoldbachChowla.Analytic.PrimeThetaShell
import GoldbachChowla.Weight.DensitySign

/-! Actual prime-tuple coordinates, actual signed loss, and a pointwise
certificate cell bound. The loss uses the literal manuscript integrand.
No tuple reconstruction, global mass estimate or distribution field is
assumed by these definitions.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Topology

namespace GoldbachChowla

open Filter Finset Real

variable {r : ℕ}

def sourceFreePrimeProduct (x : Fin r → ℕ) : ℕ := ∏ i, x i

def sourcePrimeTupleProduct (x : Fin r → ℕ) (q : ℕ) : ℕ := sourceFreePrimeProduct x*q

def sourcePrimeTupleCoordinates (x : Fin r → ℕ) (q : ℕ) : Fin r → ℝ :=
  fun i => Real.log (x i)/Real.log (sourcePrimeTupleProduct x q)

def sourcePrimeTupleLoss (x : Fin r → ℕ) (q : ℕ) : ℝ :=
  actualLossIntegrand r (sourcePrimeTupleCoordinates x q)*
    (Real.log q*∏ i, Real.log (x i))/(Real.log (sourcePrimeTupleProduct x q))^r

theorem sourceFreePrimeProduct_pos (x : Fin r → ℕ) (hx : ∀ i, (x i).Prime) :
    0 < sourceFreePrimeProduct x := Finset.prod_pos fun i hi => (hx i).pos

theorem sourcePrimeTupleProduct_gt_one (x : Fin r → ℕ) (q : ℕ)
    (hx : ∀ i, (x i).Prime) (hq : q.Prime) : 1 < sourcePrimeTupleProduct x q := by
  have hM := sourceFreePrimeProduct_pos x hx
  have hq2 := hq.two_le
  unfold sourcePrimeTupleProduct
  nlinarith

theorem sourceFreePrimeProduct_log (x : Fin r → ℕ) (hx : ∀ i, (x i).Prime) :
    Real.log (sourceFreePrimeProduct x) = ∑ i, Real.log (x i) := by
  unfold sourceFreePrimeProduct
  rw [Nat.cast_prod, Real.log_prod]
  intro i hi
  exact_mod_cast (hx i).ne_zero

theorem sourcePrimeTuple_log_product (x : Fin r → ℕ) (q : ℕ)
    (hx : ∀ i, (x i).Prime) (hq : q.Prime) :
    Real.log (sourcePrimeTupleProduct x q) = (∑ i, Real.log (x i))+Real.log q := by
  have hM : (sourceFreePrimeProduct x : ℝ) ≠ 0 := by
    exact_mod_cast (sourceFreePrimeProduct_pos x hx).ne'
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
  rw [sourcePrimeTupleProduct, Nat.cast_mul, Real.log_mul hM hq0]
  congr 1
  unfold sourceFreePrimeProduct
  rw [Nat.cast_prod, Real.log_prod]
  intro i hi
  exact_mod_cast (hx i).ne_zero

theorem sourcePrimeTuple_projectionVector (x : Fin r → ℕ) (q : ℕ)
    (hx : ∀ i, (x i).Prime) (hq : q.Prime) :
    projectionVector r (sourcePrimeTupleCoordinates x q) =
      List.ofFn (sourcePrimeTupleCoordinates x q) ++
        [Real.log q/Real.log (sourcePrimeTupleProduct x q)] := by
  have hlog : Real.log (sourcePrimeTupleProduct x q) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast sourcePrimeTupleProduct_gt_one x q hx hq)).ne'
  have hsum : (∑ i, sourcePrimeTupleCoordinates x q i) =
      (∑ i, Real.log (x i))/Real.log (sourcePrimeTupleProduct x q) := by
    exact (Finset.sum_div _ _ _).symm
  have hdep : 1-(∑ i, sourcePrimeTupleCoordinates x q i) =
      Real.log q/Real.log (sourcePrimeTupleProduct x q) := by
    rw [hsum]
    field_simp [hlog]
    linarith only [sourcePrimeTuple_log_product x q hx hq]
  simpa only [projectionVector, hdep]

theorem sourcePrimeTuple_projection_product (x : Fin r → ℕ) (q : ℕ)
    (hx : ∀ i, (x i).Prime) (hq : q.Prime) :
    (projectionVector r (sourcePrimeTupleCoordinates x q)).prod =
      ((∏ i, Real.log (x i))*Real.log q)/(Real.log (sourcePrimeTupleProduct x q))^(r+1) := by
  have hlog : Real.log (sourcePrimeTupleProduct x q) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast sourcePrimeTupleProduct_gt_one x q hx hq)).ne'
  rw [sourcePrimeTuple_projectionVector x q hx hq]
  simp only [List.prod_append, List.prod_singleton, List.prod_ofFn,
    sourcePrimeTupleCoordinates, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, pow_succ]
  field_simp [hlog]

theorem sourcePrimeTupleLoss_eq_charge (x : Fin r → ℕ) (q : ℕ)
    (hx : ∀ i, (x i).Prime) (hq : q.Prime)
    (hdomain : actualDensityDomain r (sourcePrimeTupleCoordinates x q)) :
    sourcePrimeTupleLoss x q = Real.log (sourcePrimeTupleProduct x q)*
      (-indexSubsetSum (projectionVector r (sourcePrimeTupleCoordinates x q))) := by
  have hlog : 0 < Real.log (sourcePrimeTupleProduct x q) :=
    Real.log_pos (by exact_mod_cast sourcePrimeTupleProduct_gt_one x q hx hq)
  have hqlog : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hxlog : 0 < ∏ i, Real.log (x i) :=
    Finset.prod_pos fun i hi => Real.log_pos (by exact_mod_cast (hx i).one_lt)
  unfold sourcePrimeTupleLoss
  rw [actualLossIntegrand, if_pos hdomain, sourcePrimeTuple_projection_product x q hx hq]
  field_simp [hlog.ne', hqlog.ne', hxlog.ne']
  ring

theorem sourcePrimeTupleLoss_nonneg (x : Fin r → ℕ) (q : ℕ) :
    0 ≤ sourcePrimeTupleLoss x q := by
  unfold sourcePrimeTupleLoss
  exact div_nonneg
    (mul_nonneg (actualLossIntegrand_nonneg_unconditional _ _)
      (mul_nonneg (Real.log_natCast_nonneg _)
        (Finset.prod_nonneg fun i hi => Real.log_natCast_nonneg _)))
    (pow_nonneg (Real.log_natCast_nonneg _) _)

/-- A literal pointwise bound on the actual tuple loss in one actual
certificate cell. Only the elementary positive denominator bound is left
as an argument; no charge or distribution estimate is assumed. -/
theorem sourcePrimeTupleLoss_le_cellCharge (m : ℕ) (hm : 8 ≤ m)
    (t : List ℕ) (ht : t.length = r) (hbudget : t.sum+t.getLastD 0 < m)
    (x : Fin r → ℕ) (q : ℕ)
    (hcell : sourcePrimeTupleCoordinates x q ∈ Certificate.halfOpenProjectionCell m r t)
    (L : ℝ) (hL : 0 < L) (hLn : L ≤ Real.log (sourcePrimeTupleProduct x q)) :
    sourcePrimeTupleLoss x q ≤
      ((Certificate.cellCharge m t : ℝ)/Certificate.scale*(m : ℝ)^r)/L^r*
        (Real.log q*∏ i, Real.log (x i)) := by
  have hphi := Certificate.actualLossIntegrand_le_cellCharge_on_cube m hm r t ht hbudget
    (sourcePrimeTupleCoordinates x q) hcell
  have hnum : 0 ≤ Real.log q*∏ i, Real.log (x i) :=
    mul_nonneg (Real.log_natCast_nonneg _)
      (Finset.prod_nonneg fun i hi => Real.log_natCast_nonneg _)
  have hphip : 0 ≤ actualLossIntegrand r (sourcePrimeTupleCoordinates x q) :=
    actualLossIntegrand_nonneg_unconditional _ _
  unfold sourcePrimeTupleLoss
  calc
    _ ≤ (actualLossIntegrand r (sourcePrimeTupleCoordinates x q)*
        (Real.log q*∏ i, Real.log (x i)))/L^r :=
      div_le_div_of_nonneg_left (mul_nonneg hphip hnum) (pow_pos hL _)
        (pow_le_pow_left₀ hL.le hLn _)
    _ ≤ (((Certificate.cellCharge m t : ℝ)/Certificate.scale*(m : ℝ)^r)*
        (Real.log q*∏ i, Real.log (x i)))/L^r :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hphi hnum) (pow_nonneg hL.le _)
    _ = _ := by ring

end GoldbachChowla
