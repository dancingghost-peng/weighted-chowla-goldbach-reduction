import GoldbachChowla.Analytic.SourceFiniteFactorFormula
import GoldbachChowla.Analytic.PrimeFactorCardBound

/-! For a lower bound on total mass, deleting nonunit composite terms
helps because they are nonpositive. Only the positive prime terms need
to be paid, at a cost bounded by log(N)^2 / log(2). -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

def unprojectedSource (s : Shell) : Source := fun N n =>
  if shellMem s N n ∧ sourceRegion s N n then Real.log n*integerWeight n else 0

theorem actualSource_eq_unitProjected_unprojected (s : Shell) (N n : ℕ) :
    actualSource s N n = if n.Coprime N then unprojectedSource s N n else 0 := by
  unfold actualSource unprojectedSource
  by_cases hu : n.Coprime N
  · rw [if_pos hu]
    by_cases hs : shellMem s N n ∧ sourceRegion s N n
    · rw [if_pos hs, if_pos ⟨hs.1, hu, hs.2⟩]
    · rw [if_neg hs, if_neg (fun h => hs ⟨h.1, h.2.2⟩)]
  · rw [if_neg hu, if_neg (fun h => hu h.2.1)]

theorem unprojectedSource_composite_nonpos (s : Shell) (N n : ℕ) (hp : ¬ n.Prime) :
    unprojectedSource s N n ≤ 0 := by
  unfold unprojectedSource
  split_ifs with hs
  · exact mul_nonpos_of_nonneg_of_nonpos (Real.log_natCast_nonneg n)
      (integerWeight_nonpos_on_sourceRegion s N n hs.2 hp)
  · exact le_rfl

theorem unprojectedSource_on_prime_le (s : Shell) (N n : ℕ) (hp : n.Prime) :
    unprojectedSource s N n ≤ Real.log n := by
  unfold unprojectedSource
  split_ifs
  · simp only [integerWeight_prime hp,mul_one,le_refl]
  · exact Real.log_natCast_nonneg n

theorem unprojectedSource_sub_prime_deletion_le (s : Shell) (N n : ℕ) :
    unprojectedSource s N n -
      (if n.Prime ∧ ¬ n.Coprime N then Real.log n else 0) ≤ actualSource s N n := by
  rw [actualSource_eq_unitProjected_unprojected]
  by_cases hu : n.Coprime N
  · rw [if_pos hu, if_neg (fun h => h.2 hu), sub_zero]
  · rw [if_neg hu]
    by_cases hp : n.Prime
    · simp only [hp,hu,not_false_eq_true,and_self,ite_true]
      exact sub_nonpos.mpr (unprojectedSource_on_prime_le s N n hp)
    · simp only [hp,false_and,ite_false,sub_zero]
      exact unprojectedSource_composite_nonpos s N n hp

theorem prime_nonunit_log_mass_le (N : ℕ) (hN : 0 < N) :
    (∑ n ∈ Finset.Icc 1 N, if n.Prime ∧ ¬ n.Coprime N then Real.log n else 0) ≤
      (Real.log N)^2/Real.log 2 := by
  let B := (Finset.Icc 1 N).filter (fun n => n.Prime ∧ ¬ n.Coprime N)
  have hsub : B ⊆ N.primeFactors := by
    intro n hn
    obtain ⟨_,hp,hu⟩ := Finset.mem_filter.mp hn
    exact Nat.mem_primeFactors.mpr ⟨hp,hp.dvd_iff_not_coprime.mpr hu,hN.ne'⟩
  have hcard : (B.card : ℝ) ≤ Real.log N/Real.log 2 := by
    exact (show (B.card : ℝ) ≤ (N.primeFactors.card : ℝ) by
      exact_mod_cast Finset.card_le_card hsub).trans (primeFactors_card_le_log hN.ne')
  have hlogs : ∀ n ∈ B, Real.log (n : ℝ) ≤ Real.log (N : ℝ) := by
    intro n hn
    obtain ⟨hnI,_⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1,hnN⟩ := Finset.mem_Icc.mp hnI
    exact Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hnN)
  calc
    _ = ∑ n ∈ B, Real.log n := by simp only [B,Finset.sum_filter]
    _ ≤ ∑ _n ∈ B, Real.log (N : ℝ) := Finset.sum_le_sum hlogs
    _ = (B.card : ℝ)*Real.log N := by simp
    _ ≤ (Real.log N/Real.log 2)*Real.log N :=
      mul_le_mul_of_nonneg_right hcard (Real.log_natCast_nonneg N)
    _ = _ := by ring

theorem actualSource_mass_lower_of_unprojected (s : Shell) (N : ℕ) (hN : 0 < N) :
    (∑ n ∈ Finset.Icc 1 N, unprojectedSource s N n) - (Real.log N)^2/Real.log 2 ≤
      ∑ n ∈ Finset.Icc 1 N, actualSource s N n := by
  have hpoint := Finset.sum_le_sum
    (fun n (_ : n ∈ Finset.Icc 1 N) => unprojectedSource_sub_prime_deletion_le s N n)
  rw [Finset.sum_sub_distrib] at hpoint
  exact (sub_le_sub_left (prime_nonunit_log_mass_le N hN) _).trans hpoint

end GoldbachChowla
