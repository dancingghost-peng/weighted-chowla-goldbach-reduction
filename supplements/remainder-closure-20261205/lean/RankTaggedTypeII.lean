import SourceRankCaps
import TypeIIHeightSharp

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
namespace GoldbachChowla.TypeIIDefects

theorem actualReflectedSource_abs_le_rank_height (s : Shell) (N p : ℕ)
    (z : ℕ × ℕ) :
    |actualReflectedSource s N p z| ≤ Real.log N *
      sourceRankHeight (N-p*z.1*z.2).primeFactorsList.length := by
  unfold actualReflectedSource
  by_cases hrange : N-p*z.1*z.2 ∈ Finset.Ico 1 N
  · have hpos : 0 < N-p*z.1*z.2 := by have := (Finset.mem_Ico.mp hrange).1; omega
    have hle : N-p*z.1*z.2 ≤ N := (Finset.mem_Ico.mp hrange).2.le
    have hlog : Real.log ((N-p*z.1*z.2 : ℕ) : ℝ) ≤ Real.log N :=
      Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)
    exact (actualSource_abs_le_rank_height s N (N-p*z.1*z.2)).trans
      (mul_le_mul_of_nonneg_right hlog (sourceRankHeight_nonneg _))
  · rw [actualSource_eq_zero_outside_range s N (N-p*z.1*z.2) hrange,abs_zero]
    exact mul_nonneg (Real.log_natCast_nonneg N) (sourceRankHeight_nonneg _)

theorem actualSignedTypeIIInner_eq_sum_support (s : Shell) (N p V : ℕ)
    (ds vs : Finset ℕ) :
    actualSignedTypeIIInner s N p V ds vs =
      ∑ z ∈ actualTypeIISupport s N p V ds vs,
        muR z.1 * rawTypeIIEntry s N p V z.1 z.2 := by
  unfold actualTypeIISupport
  rw [Finset.sum_filter]
  unfold actualSignedTypeIIInner
  apply Finset.sum_congr rfl
  intro z hz
  by_cases h : rawTypeIIEntry s N p V z.1 z.2 = 0 <;> simp [h]

def actualTypeIIRankCount (s : Shell) (N p V : ℕ)
    (ds vs : Finset ℕ) (r : ℕ) : ℕ :=
  ((actualTypeIISupport s N p V ds vs).filter fun z =>
    (N-p*z.1*z.2).primeFactorsList.length = r).card

theorem actualSignedTypeIIInner_abs_le_rank_tags (s : Shell)
    (N p V : ℕ) (ds vs : Finset ℕ)
    (hprod : ∀ z ∈ TypeIIBox ds vs, 1 < z.1*z.2 ∧ z.2 ≤ z.1*z.2) :
    |actualSignedTypeIIInner s N p V ds vs| ≤
      Real.log N * (∑ z ∈ actualTypeIISupport s N p V ds vs,
        sourceRankHeight (N-p*z.1*z.2).primeFactorsList.length) := by
  rw [actualSignedTypeIIInner_eq_sum_support]
  calc
    _ ≤ ∑ z ∈ actualTypeIISupport s N p V ds vs,
        |muR z.1 * rawTypeIIEntry s N p V z.1 z.2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ actualTypeIISupport s N p V ds vs,
        Real.log N * sourceRankHeight (N-p*z.1*z.2).primeFactorsList.length := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨h1,h2⟩ := hprod z (actualTypeIISupport_subset s N p V ds vs hz)
      rw [abs_mul]
      calc
        _ ≤ 1 * |actualSource s N (N-p*z.1*z.2)| :=
          mul_le_mul (muR_abs_le_one z.1)
            (rawTypeIIEntry_abs_le_source s N p V z.1 z.2 h1 h2)
            (abs_nonneg _) (by norm_num)
        _ = |actualReflectedSource s N p z| := by simp [actualReflectedSource]
        _ ≤ _ := actualReflectedSource_abs_le_rank_height s N p z
    _ = _ := by rw [Finset.mul_sum]

#print axioms actualSignedTypeIIInner_abs_le_rank_tags
#print axioms actualReflectedSource_abs_le_rank_height
end GoldbachChowla.TypeIIDefects
