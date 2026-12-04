import GoldbachChowla.Analytic.SourceRectangularPrefixBV
import GoldbachChowla.Analytic.SourceRectangularRealPrefix
import GoldbachChowla.Analytic.SourceFiniteGridEnvelope

/-! A uniform finite family of literal prime rectangles.  The common
nonnegative envelope is chosen before taking the source prefix maximum.
The logarithmic number of boxes is paid only in the distribution error;
this lemma imposes no such multiplicity on a boundary union's mass. -/

set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace GoldbachChowla

theorem sourcePrimeRectangleFamily_common_error_BV_nat {ι : Type*}
    (k A h : ℕ) (B σ W K : ℝ) (hB : 2 ≤ B) (hσ : 0 < σ)
    (hW : 0 < W) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ Q : ℕ, ∀ T : Finset ι, ∀ c : ι → ℝ,
      ∀ (I : ι → Fin k → Finset ℕ) (P : ι → (Fin k → ℕ) → Prop),
      ∀ Na U a b : ι → ℕ,
      (Q : ℝ) ≤ Real.sqrt N/(Real.log N)^(A+h+10) →
      (T.card : ℝ) ≤ K*(Real.log N)^h → (∀ i ∈ T, |c i| ≤ W) →
      (∀ i ∈ T, 0 < Na i ∧ 0 < U i ∧ a i ≤ b i ∧ b i ≤ U i ∧
        (N : ℝ)^σ ≤ U i ∧ Na i*U i ≤ 2*N ∧
        Real.sqrt (Na i : ℝ)*Real.sqrt (U i) ≤ B*Real.sqrt N ∧
        Real.sqrt (Na i : ℝ)+Real.sqrt (U i) ≤ B*(N : ℝ)^(1/2-σ)) →
      (∑ q ∈ Finset.Icc 1 Q, ∑ i ∈ T, |c i| *
        sourcePrimeProductPrefixDiscrepancyMax (I i) (P i) N (Finset.Ioc (a i) (b i))
          N 0 0 (Na i) (U i) q) ≤ C*N/(Real.log N)^A := by
  obtain ⟨Crect, hCrect, hrect⟩ := sourcePrimeProductPrefixBV_nat k (A+h) B σ hB hσ
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨K*W*Crect, by positivity, ?_⟩
  filter_upwards [hrect, hlog.eventually_ge_atTop 1] with N hN hL
  intro Q T c I P Na U a b hQ hcard hc hgeom
  have hLp : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hL
  have hrow : ∀ i ∈ T,
      |c i| * (∑ q ∈ Finset.Icc 1 Q,
        sourcePrimeProductPrefixDiscrepancyMax (I i) (P i) N (Finset.Ioc (a i) (b i))
          N 0 0 (Na i) (U i) q) ≤ W*Crect*N/(Real.log N)^(A+h) := by
    intro i hi
    obtain ⟨hNa,hU,hab,hbU,hNU,hprod,hS,hT⟩ := hgeom i hi
    have hbound := hN Q (Na i) (U i) (a i) (b i) (I i) (P i)
      hQ hNa hU hab hbU hNU hprod hS hT
    calc
      _ ≤ |c i| * (Crect*N/(Real.log N)^(A+h)) :=
        mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
      _ ≤ W * (Crect*N/(Real.log N)^(A+h)) :=
        mul_le_mul_of_nonneg_right (hc i hi) (by positivity)
      _ = _ := by ring
  calc
    _ = ∑ i ∈ T, |c i| * (∑ q ∈ Finset.Icc 1 Q,
        sourcePrimeProductPrefixDiscrepancyMax (I i) (P i) N (Finset.Ioc (a i) (b i))
          N 0 0 (Na i) (U i) q) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      exact (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ i ∈ T, W*Crect*N/(Real.log N)^(A+h) := Finset.sum_le_sum hrow
    _ = (T.card : ℝ)*(W*Crect*N/(Real.log N)^(A+h)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K*(Real.log N)^h)*(W*Crect*N/(Real.log N)^(A+h)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by
      rw [pow_add]
      field_simp [hLp.ne']

end GoldbachChowla
