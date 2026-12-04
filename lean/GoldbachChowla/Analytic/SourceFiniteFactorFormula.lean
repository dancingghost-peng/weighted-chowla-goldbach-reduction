import GoldbachChowla.Source.SmallFactorCancellation

/-! An exact rough squarefree formula for the actual signed source.
The finite subset charge is evaluated on the original prime-factor vector;
all shell and unit restrictions remain present. -/
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace GoldbachChowla

def sourceFactorSupport (s : Shell) (N n : ℕ) : Prop :=
  shellMem s N n ∧ n.Coprime N ∧ 1 < n ∧ AllPrimeFactorsRough n ∧
    Squarefree n ∧ (n.Prime ∨ CoagulationRegion (logVector n n))

theorem not_largeSquareCorrection_of_squarefree {n : ℕ} (hn : Squarefree n) :
    ¬ largeSquareCorrection n := by
  rintro ⟨p,hp,_,hsq⟩
  exact (Nat.squarefree_iff_prime_squarefree.mp hn p hp) (by simpa only [pow_two] using hsq)

theorem sourceFactorSupport_sourceRegion (s : Shell) (N n : ℕ)
    (h : sourceFactorSupport s N n) : sourceRegion s N n := by
  obtain ⟨hJ,hunit,hn,hrough,hsq,hshape⟩ := h
  rcases hshape with hp | hC
  · exact Or.inl ⟨hJ,hp⟩
  · by_cases hp : n.Prime
    · exact Or.inl ⟨hJ,hp⟩
    · exact Or.inr ⟨⟨hJ,hp,hC⟩,not_largeSquareCorrection_of_squarefree hsq⟩

theorem actualSource_nonzero_sourceFactorSupport (s : Shell) (N n : ℕ)
    (hF : actualSource s N n ≠ 0) : sourceFactorSupport s N n := by
  obtain ⟨hJ,hunit,hregion⟩ := actualSource_support s N n hF
  refine ⟨hJ,hunit,actualSource_nonzero_gt_one s N n hF,
    actualSource_nonzero_rough s N n hF,actualSource_nonzero_squarefree s N n hF,?_⟩
  rcases hregion with hp | hC
  · exact Or.inl hp.2
  · exact Or.inr hC.1.2.2

theorem actualSource_finite_factor_formula (s : Shell) (N n : ℕ) :
    actualSource s N n = if sourceFactorSupport s N n then
      Real.log n * indexSubsetSum (logVector n n) else 0 := by
  by_cases h : sourceFactorSupport s N n
  · have hreg := sourceFactorSupport_sourceRegion s N n h
    have hweight := integerWeight_eq_indexSubsetSum_of_rough_squarefree n h.2.2.1
      h.2.2.2.1 h.2.2.2.2.1
    have hsupport : shellMem s N n ∧ n.Coprime N ∧ sourceRegion s N n := ⟨h.1,h.2.1,hreg⟩
    rw [if_pos h]
    simp only [actualSource,if_pos hsupport,hweight]
  · rw [if_neg h]
    by_contra hF
    exact h (actualSource_nonzero_sourceFactorSupport s N n hF)

theorem sourceFactorSupport_factor_count (s : Shell) (N n : ℕ)
    (h : sourceFactorSupport s N n) : n.primeFactorsList.length ≤ 16 :=
  primeFactorsList_length_le_sixteen_of_rough n h.2.2.1 h.2.2.2.1

end GoldbachChowla
