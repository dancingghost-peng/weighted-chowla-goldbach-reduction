import GoldbachChowla.Weight.ExplicitWeight
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The actual coordinate-projection integrals of the manuscript. The
definitions alone do not assert measurability, integrability or the certificate. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open MeasureTheory

namespace GoldbachChowla

def projectionVector (r : ℕ) (x : Fin r → ℝ) : List ℝ :=
  List.ofFn x ++ [1 - ∑ i, x i]

def actualDensityDomain (r : ℕ) (x : Fin r → ℝ) : Prop :=
  WeightH (projectionVector r x) ∧ (projectionVector r x).Pairwise (· ≤ ·)

def actualLossIntegrand (r : ℕ) (x : Fin r → ℝ) : ℝ := by
  classical
  exact if actualDensityDomain r x then
    - indexSubsetSum (projectionVector r x) / (projectionVector r x).prod
  else 0

/-- `volume` is the product Lebesgue measure of the free coordinates. -/
def actualDensityLoss (r : ℕ) : ℝ := ∫ x : Fin r → ℝ, actualLossIntegrand r x

/-- r=1,...,15 corresponds exactly to k=2,...,16 prime factors. -/
def actualDensity : ℝ := 1 - ∑ r ∈ Finset.Icc 1 15, actualDensityLoss r

def DensityIntegrable : Prop := ∀ r ∈ Finset.Icc 1 15, Integrable (actualLossIntegrand r)

def ActualWeightSign : Prop := ∀ U : List ℝ, WeightH U → indexSubsetSum U ≤ 0

private theorem positive_list_product (l : List ℝ) (hl : ∀ u ∈ l, 0 < u) :
    0 < l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simpa only [List.prod_cons] using
      mul_pos (hl a (by simp)) (ih (fun u hu => hl u (by simp [hu])))

theorem projectionVector_length (r : ℕ) (x : Fin r → ℝ) :
    (projectionVector r x).length = r+1 := by
  simp [projectionVector]

theorem projectionVector_sum (r : ℕ) (x : Fin r → ℝ) :
    (projectionVector r x).sum = 1 := by
  simp [projectionVector, List.sum_append, List.sum_ofFn]

theorem actualLossIntegrand_eq_zero_of_not_domain (r : ℕ) (x : Fin r → ℝ)
    (hx : ¬ actualDensityDomain r x) : actualLossIntegrand r x = 0 := by
  simp [actualLossIntegrand, hx]

/-- Bounded away from zero on the real domain; no statement of integrability. -/
theorem projectionVector_positive_on_domain (r : ℕ) (x : Fin r → ℝ)
    (hx : actualDensityDomain r x) :
    ∀ u ∈ projectionVector r x, 0 < u := by
  intro u hu
  have hrough := hx.1.2.1 u hu
  have hnu : (0 : ℝ) < weightNu := by norm_num [weightNu]
  exact hnu.trans_le hrough

theorem actualLossIntegrand_nonneg (hsign : ActualWeightSign) (r : ℕ) (x : Fin r → ℝ) :
    0 ≤ actualLossIntegrand r x := by
  unfold actualLossIntegrand
  split_ifs with hx
  · apply div_nonneg
    · exact neg_nonneg.mpr (hsign _ hx.1)
    · exact le_of_lt (positive_list_product _ (projectionVector_positive_on_domain r x hx))
  · exact le_rfl

end GoldbachChowla
