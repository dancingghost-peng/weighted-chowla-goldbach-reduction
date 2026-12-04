import TypeIIDefects.LowProductPayout
import Mathlib.Data.Nat.Log

/-! Sum the actual canonical low-product payout over any selected dyadic
indices. The number of indices is proved logarithmic, and all cutoffs remain
uniformly quantified after the eventual target threshold. -/

set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Topology Classical

namespace GoldbachChowla.TypeIIDefects

def lowProductDyadicCountConstant : ℝ := 1 / Real.log (2 : ℝ) + 1

theorem lowProduct_dyadic_index_card_le (N : ℕ) (I : Finset ℕ)
    (hN : 0 < N) (hL : 1 ≤ Real.log (N : ℝ))
    (hI : I ⊆ Finset.range (Nat.log 2 N + 1)) :
    (I.card : ℝ) ≤ lowProductDyadicCountConstant * Real.log N := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hpower : (2 : ℝ)^(Nat.log 2 N) ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hN)
  have hlogs := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ)<2) _) hpower
  rw [Real.log_pow] at hlogs
  have hindex : (Nat.log 2 N : ℝ) ≤ Real.log N / Real.log (2 : ℝ) :=
    (le_div_iff₀ hlog2).mpr hlogs
  have hc : (I.card : ℝ) ≤ (Nat.log 2 N : ℝ) + 1 := by
    have hh := Finset.card_le_card hI
    simp only [Finset.card_range] at hh
    exact_mod_cast hh
  calc
    _ ≤ (Nat.log 2 N : ℝ) + 1 := hc
    _ ≤ Real.log N / Real.log (2 : ℝ) + Real.log N := add_le_add hindex hL
    _ = _ := by unfold lowProductDyadicCountConstant; ring

/-- Actual payout after summing the complete original low-product boxes.
The deterministic premises describe their dyadic indices, integer cutoffs and
the old BV modulus boundary. No unproved source or center estimate is assumed. -/
theorem actualLowCompleteQuotientDyadic_log_precision (s : Shell)
    (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) (A : ℕ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℕ in atTop, Even N → ∀ I : Finset ℕ,
        ∀ U V R Q : ℕ → ℕ, ∀ ps : ℕ → Finset ℕ,
        I ⊆ Finset.range (Nat.log 2 N + 1) →
        (∀ i ∈ I, 1 ≤ V i ∧ 1 ≤ R i ∧ R i ≤ N ∧ (N : ℝ)^δ ≤ U i ∧
          (Q i : ℝ) ≤ Real.sqrt N / (Real.log N)^b ∧
          (∀ p ∈ ps i, p.Prime ∧ (N : ℝ)^η ≤ p ∧ p ≤ N) ∧
          (∀ p ∈ ps i, p * R i ≤ Q i) ∧ (∀ p ∈ ps i, 2*p < N)) →
        |∑ i ∈ I, actualLowCompleteQuotientBox s N (U i) (V i) (R i) (ps i)| ≤
          C * N / (Real.log N)^A := by
  obtain ⟨b, hb, C, hC, hbox⟩ :=
    actualLowCompleteQuotientBox_log_precision s δ η hδ hη (A+1)
  have hD : 0 < lowProductDyadicCountConstant := by
    unfold lowProductDyadicCountConstant
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    positivity
  have hloginf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨b, hb, lowProductDyadicCountConstant * C, mul_pos hD hC, ?_⟩
  filter_upwards [hbox, hloginf.eventually_ge_atTop 1, eventually_ge_atTop (2 : ℕ)]
    with N hboxN hL hN
  intro heven I U V R Q ps hI hcond
  have hLp : 0 < Real.log (N : ℝ) := by linarith
  have hB : 0 ≤ C * N / (Real.log N)^(A+1) := by positivity
  have hterm : ∀ i ∈ I,
      |actualLowCompleteQuotientBox s N (U i) (V i) (R i) (ps i)| ≤
        C * N / (Real.log N)^(A+1) := by
    intro i hi
    obtain ⟨hV, hR, hRN, hU, hQ, hps, hPR, hpN⟩ := hcond i hi
    exact hboxN heven (U i) (V i) (R i) (Q i) (ps i) hV hR hRN hU hQ hps hPR hpN
  calc
    _ ≤ ∑ i ∈ I, |actualLowCompleteQuotientBox s N (U i) (V i) (R i) (ps i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ I, C * N / (Real.log N)^(A+1) := Finset.sum_le_sum hterm
    _ = (I.card : ℝ) * (C * N / (Real.log N)^(A+1)) := by simp
    _ ≤ (lowProductDyadicCountConstant * Real.log N) *
        (C * N / (Real.log N)^(A+1)) := mul_le_mul_of_nonneg_right
      (lowProduct_dyadic_index_card_le N I (by omega) hL hI) hB
    _ = _ := by rw [pow_succ]; field_simp

#print axioms actualLowCompleteQuotientDyadic_log_precision

end GoldbachChowla.TypeIIDefects
