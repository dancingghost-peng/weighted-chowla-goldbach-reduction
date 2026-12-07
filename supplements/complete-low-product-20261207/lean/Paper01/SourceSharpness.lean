import SourceHeightSharp

/-! The rank-seven formula evaluated on the actual signed integer source. -/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace GoldbachChowla.TypeIIDefects.Paper01

theorem actualSource_rankSeven_eq (s : Shell) (N n : ℕ)
    {a b c d e f g : ℝ} (hn : 1 < n) (hshell : shellMem s N n)
    (hunit : n.Coprime N) (hregion : sourceRegion s N n)
    (hrough : AllPrimeFactorsRough n) (hsquarefree : Squarefree n)
    (hcoag : CoagulationRegion (logVector n n))
    (hvector : logVector n n = [a,b,c,d,e,f,g])
    (hlarge : ∀ u ∈ [a,b,c,d,e,f,g], (1 / 8 : ℝ) < u) :
    actualSource s N n = Real.log n * (-548 / 5) := by
  have hH : WeightH [a,b,c,d,e,f,g] := by
    refine ⟨hvector ▸ hcoag, ?_, by simp⟩
    intro u hu
    have h := hlarge u hu
    change (1 / 16 : ℝ) ≤ u
    linarith
  have hs : shellMem s N n ∧ n.Coprime N ∧ sourceRegion s N n :=
    ⟨hshell, hunit, hregion⟩
  rw [actualSource, ite_eq_left hs]
  rw [integerWeight_eq_indexSubsetSum_of_rough_squarefree n hn hrough hsquarefree,
    hvector, indexSubsetSum_seven_eq_neg_548_fifths_of_large hH hlarge]

end GoldbachChowla.TypeIIDefects.Paper01
