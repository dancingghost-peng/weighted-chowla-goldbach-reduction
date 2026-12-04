import GoldbachChowla.Analytic.FullPrefixWeightedError
import GoldbachChowla.Analytic.TriangularModulusRange
import GoldbachChowla.Analytic.TriangularTruncation
import GoldbachChowla.Analytic.DiscreteTailGY

/-! A complete application of a full-source maximal-prefix BV estimate to
the actual complementary tail. The single remaining premise in this file
is explicitly named and centered at the full finite source prefix. It is
not asserted to follow from the ordinary prime BV theorem. -/

set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Topology

namespace GoldbachChowla

/-- The full-source BV obligation needed by the discrete tail. All
prefixes use the same finite maximum. Only moduli coprime to the target
are required. The center is the full source prefix, not the unit sample. -/
def ActualFullPrefixBV (s : Shell) : Prop :=
  ∀ A : ℕ, ∃ b : ℝ, 0 ≤ b ∧ ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, Even N → ∀ Q : ℕ,
      (Q : ℝ) ≤ Real.sqrt N / (Real.log N) ^ b →
      (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => q.Coprime N),
        fullSourcePrefixMaxError (actualSource s) N q) ≤
          C * N / (Real.log N) ^ A

theorem actualSource_retainedTail_log_precision_of_fullPrefixBV
    (s : Shell) (hBV : ActualFullPrefixBV s) (B0 : ℕ) (P : ℝ) :
    ∃ c0 : ℕ, ∀ c : ℕ, c0 ≤ c → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℕ in atTop, Even N →
        |squareTruncatedTail (actualSource s) (cutoff c N) N
            (commonTruncation B0 N) -
          discreteTailMain (actualSource s) (cutoff c N) N
            (commonTruncation B0 N)| ≤ C * N / (Real.log N) ^ P := by
  obtain ⟨b, hb, Cavg, hCavg, havg⟩ := hBV (2 * Nat.ceil P + 12)
  let c0 : ℕ := Nat.ceil (2 * (B0 : ℝ) + b + 2)
  refine ⟨c0, ?_⟩
  intro c hc
  have hgap : 2 * (B0 : ℝ) + b + 2 ≤ (c : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hc)
  have hrange := eventually_triangularModulusCutoff_le B0 c b hb hgap
  let S : ℕ → Finset ℕ := fun N =>
    (Finset.Icc 1 (triangularModulusCutoff B0 c N)).filter (fun q => q.Coprime N)
  have hS : ∀ᶠ N : ℕ in atTop, S N ⊆ Finset.Icc 1 N := by
    filter_upwards [hrange] with N hN
    intro q hq
    obtain ⟨hqI, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hqI
    exact Finset.mem_Icc.mpr ⟨hq1, hqQ.trans hN.2⟩
  have haverage : ∃ Cavg : ℝ, 0 < Cavg ∧
      ∀ᶠ N : ℕ in atTop, Even N →
        (∑ q ∈ S N, fullSourcePrefixMaxError (actualSource s) N q) ≤
          Cavg * N / (Real.log N) ^ (2 * Nat.ceil P + 12) := by
    refine ⟨Cavg, hCavg, ?_⟩
    filter_upwards [havg, hrange] with N hN hr
    intro heven
    exact hN heven (triangularModulusCutoff B0 c N) hr.1
  obtain ⟨C, hC, hweighted⟩ :=
    actualSource_fullPrefix_weighted_log_precision_of_average s P S hS haverage
  refine ⟨C, hC, ?_⟩
  filter_upwards [hweighted, eventually_ge_atTop (2 : ℕ)] with N hN hN2
  intro heven
  exact (actualSource_squareTruncatedTail_error_le_unit_fullPrefixMaxError s
    (cutoff c N) N (commonTruncation B0 N) (cutoff_pos_of_two_le c N hN2)).trans
      (hN heven)

/-- Every sufficiently large *fixed* cutoff exponent works. In
particular one can select a cutoff before stating the reflected-core
budget; this theorem does not modify a cutoff already fixed in a budget. -/
theorem actualSource_largeTail_log_precision_of_fullPrefixBV
    (s : Shell) (hBV : ActualFullPrefixBV s) (P : ℝ) :
    ∃ c0 : ℕ, ∀ c : ℕ, c0 ≤ c → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℕ in atTop, Even N →
        |largeTail (actualSource s) (cutoff c N) N -
          singularSeries N * plainMass (actualSource s) N| ≤
            C * N / (Real.log N) ^ P := by
  obtain ⟨B0, Ctrunc, hCtrunc, htrunc⟩ :=
    actualSource_squareTruncation_log_precision s P
  obtain ⟨c0, hretained⟩ :=
    actualSource_retainedTail_log_precision_of_fullPrefixBV s hBV B0 P
  refine ⟨c0, ?_⟩
  intro c hc
  obtain ⟨Cret, hCret, hret⟩ := hretained c hc
  obtain ⟨Cmain, hCmain, hmain⟩ :=
    actualSource_discreteTailMain_log_precision s c B0 P
  refine ⟨Ctrunc + Cret + Cmain, by positivity, ?_⟩
  filter_upwards [htrunc, hret, hmain, eventually_ge_atTop (2 : ℕ)]
    with N ht hr hm hN2
  intro heven
  have htN := ht (cutoff c N) (cutoff_pos_of_two_le c N hN2)
  have hrN := hr heven
  have hmN := hm heven
  calc
    _ ≤ |largeTail (actualSource s) (cutoff c N) N -
            squareTruncatedTail (actualSource s) (cutoff c N) N
              (commonTruncation B0 N)| +
          |squareTruncatedTail (actualSource s) (cutoff c N) N
              (commonTruncation B0 N) -
            discreteTailMain (actualSource s) (cutoff c N) N
              (commonTruncation B0 N)| +
          |discreteTailMain (actualSource s) (cutoff c N) N
              (commonTruncation B0 N) -
            singularSeries N * plainMass (actualSource s) N| := by
      have h1 := abs_sub_le
        (largeTail (actualSource s) (cutoff c N) N)
        (squareTruncatedTail (actualSource s) (cutoff c N) N (commonTruncation B0 N))
        (discreteTailMain (actualSource s) (cutoff c N) N (commonTruncation B0 N))
      have h2 := abs_sub_le
        (largeTail (actualSource s) (cutoff c N) N)
        (discreteTailMain (actualSource s) (cutoff c N) N (commonTruncation B0 N))
        (singularSeries N * plainMass (actualSource s) N)
      linarith only [h1, h2]
    _ ≤ Ctrunc * N / (Real.log N) ^ P +
          Cret * N / (Real.log N) ^ P + Cmain * N / (Real.log N) ^ P :=
      add_le_add (add_le_add htN hrN) hmN
    _ = _ := by ring

end GoldbachChowla
