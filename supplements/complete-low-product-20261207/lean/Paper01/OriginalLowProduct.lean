import TypeIIDefects.LowProductDyadic
import TypeIIDefects.ActualSupportAsymptotic
import RankTaggedTypeII
import TypeIIHeightSharp

/-! Paper 01. The estimate is stated directly for the original Vaughan
rectangles and propagated to the full sum minus its exact high-product part. -/

set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Classical Topology

namespace GoldbachChowla.TypeIIDefects.Paper01

def canonicalOriginalBox (N U : ℕ) (ps : Finset ℕ)
    (inner : ℕ → Finset ℕ → Finset ℕ → ℝ) : ℝ :=
  ∑ p ∈ ps, (Real.log (p : ℝ) / Real.log (N : ℝ)) *
    inner p (Finset.Icc (U + 1) (N / p)) (Finset.Icc 1 (N / p))

def canonicalOriginalLow (s : Shell) (N U V R : ℕ) (ps : Finset ℕ) : ℝ :=
  canonicalOriginalBox N U ps (fun p => lowProductSignedTypeIIInner s N p V R)

def canonicalOriginalHigh (s : Shell) (N U V R : ℕ) (ps : Finset ℕ) : ℝ :=
  canonicalOriginalBox N U ps (fun p => highProductSignedTypeIIInner s N p V R)

def canonicalOriginalFull (s : Shell) (N U V : ℕ) (ps : Finset ℕ) : ℝ :=
  canonicalOriginalBox N U ps (fun p => actualSignedTypeIIInner s N p V)

theorem canonicalOriginalLow_eq_quotient (s : Shell) (N U V R : ℕ)
    (ps : Finset ℕ) (hp : ∀ p ∈ ps, 0 < p) :
    canonicalOriginalLow s N U V R ps = actualLowCompleteQuotientBox s N U V R ps := by
  exact (actualLowCompleteQuotientBox_eq_canonical_original s N U V R ps hp).symm

theorem canonicalOriginalFull_eq_low_add_high (s : Shell) (N U V R : ℕ)
    (ps : Finset ℕ) :
    canonicalOriginalFull s N U V ps =
      canonicalOriginalLow s N U V R ps + canonicalOriginalHigh s N U V R ps := by
  unfold canonicalOriginalFull canonicalOriginalLow canonicalOriginalHigh canonicalOriginalBox
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  dsimp only
  rw [actualSignedTypeIIInner_eq_low_add_high s N p V R, mul_add]

/-- Each selected family member retains every original quotient. The indices
are finite, natural, and logarithmically many. The choice of each prime set
and cutoff may depend on the target. -/
theorem canonicalOriginalLowFamily_log_precision (s : Shell)
    (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) (A : ℕ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℕ in atTop, Even N → ∀ I : Finset ℕ,
        ∀ U V R Q : ℕ → ℕ, ∀ ps : ℕ → Finset ℕ,
        I ⊆ Finset.range (Nat.log 2 N + 1) →
        (∀ i ∈ I, 1 ≤ V i ∧ 1 ≤ R i ∧ R i ≤ N ∧ (N : ℝ)^δ ≤ U i ∧
          (Q i : ℝ) ≤ Real.sqrt N / (Real.log N)^b ∧
          (∀ p ∈ ps i, p.Prime ∧ (N : ℝ)^η ≤ p ∧ p ≤ N) ∧
          (∀ p ∈ ps i, p * R i ≤ Q i) ∧ (∀ p ∈ ps i, 2*p < N)) →
        |∑ i ∈ I, canonicalOriginalLow s N (U i) (V i) (R i) (ps i)| ≤
          C * N / (Real.log N)^A := by
  obtain ⟨b, hb, C, hC, hquotient⟩ :=
    actualLowCompleteQuotientDyadic_log_precision s δ η hδ hη A
  refine ⟨b, hb, C, hC, ?_⟩
  filter_upwards [hquotient] with N hN
  intro heven I U V R Q ps hI hcond
  have hsum :
      (∑ i ∈ I, canonicalOriginalLow s N (U i) (V i) (R i) (ps i)) =
        ∑ i ∈ I, actualLowCompleteQuotientBox s N (U i) (V i) (R i) (ps i) := by
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨_, _, _, _, _, hps, _, _⟩ := hcond i hi
    exact canonicalOriginalLow_eq_quotient s N (U i) (V i) (R i) (ps i)
      (fun p hp => (hps p hp).1.pos)
  rw [hsum]
  exact hN heven I U V R Q ps hI hcond

/-- Deleting the low coefficients from the original dyadic prime family changes
the exact signed Type II total by an arbitrary negative power of the logarithm. -/
theorem canonicalOriginalDyadic_sub_high_log_precision (s : Shell)
    (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) (A : ℕ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℕ in atTop, Even N → ∀ I : Finset ℕ,
        ∀ U V R Q : ℕ → ℕ,
        I ⊆ Finset.range (Nat.log 2 N + 1) →
        (∀ i ∈ I, 1 ≤ V i ∧ 1 ≤ R i ∧ R i ≤ N ∧ (N : ℝ)^δ ≤ U i ∧
          (Q i : ℝ) ≤ Real.sqrt N / (Real.log N)^b ∧
          (∀ p ∈ typeIIDyadicPrimes (2^i), (N : ℝ)^η ≤ p ∧ p ≤ N) ∧
          (∀ p ∈ typeIIDyadicPrimes (2^i), p * R i ≤ Q i) ∧
          (∀ p ∈ typeIIDyadicPrimes (2^i), 2*p < N)) →
        |(∑ i ∈ I, canonicalOriginalFull s N (U i) (V i) (typeIIDyadicPrimes (2^i))) -
          (∑ i ∈ I, canonicalOriginalHigh s N (U i) (V i) (R i)
            (typeIIDyadicPrimes (2^i)))| ≤ C * N / (Real.log N)^A := by
  obtain ⟨b, hb, C, hC, hlow⟩ := canonicalOriginalLowFamily_log_precision s δ η hδ hη A
  refine ⟨b, hb, C, hC, ?_⟩
  filter_upwards [hlow] with N hN
  intro heven I U V R Q hI hcond
  let ps : ℕ → Finset ℕ := fun i => typeIIDyadicPrimes (2^i)
  have hbound := hN heven I U V R Q ps hI (by
    intro i hi
    obtain ⟨hV, hR, hRN, hU, hQ, hps, hPR, hpN⟩ := hcond i hi
    refine ⟨hV, hR, hRN, hU, hQ, ?_, hPR, hpN⟩
    intro p hp
    exact ⟨(Finset.mem_filter.mp hp).2, hps p hp⟩)
  change |(∑ i ∈ I, canonicalOriginalFull s N (U i) (V i) (ps i)) -
      (∑ i ∈ I, canonicalOriginalHigh s N (U i) (V i) (R i) (ps i))| ≤ _
  have hsplit :
      (∑ i ∈ I, canonicalOriginalFull s N (U i) (V i) (ps i)) =
        (∑ i ∈ I, canonicalOriginalLow s N (U i) (V i) (R i) (ps i)) +
        (∑ i ∈ I, canonicalOriginalHigh s N (U i) (V i) (R i) (ps i)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ =>
      canonicalOriginalFull_eq_low_add_high s N (U i) (V i) (R i) (ps i))
  rw [hsplit, add_sub_cancel_right]
  exact hbound

end GoldbachChowla.TypeIIDefects.Paper01
