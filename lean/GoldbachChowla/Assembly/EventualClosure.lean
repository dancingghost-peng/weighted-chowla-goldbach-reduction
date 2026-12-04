import GoldbachChowla.Reflection.FiniteSplit
import GoldbachChowla.Reflection.ScalarClosure

/-! Conditional eventual-even assembly. OrdinaryClosureInputs is an explicit
interface, not a proved collection of analytic estimates for the actual
Harman source. Its eventual ledger, minorant, normalization and error fields
must still be supplied by independently proved analytic theorems. The open
one-sided reflected budget is separate and has no delta parameter. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

def CoreUpperEventually (F : Source) (K : ℕ → ℕ) (S B : ℕ → ℝ) : Prop :=
  EventuallyEven (fun N => completeCore F K S N ≤ (1 / 30) * B N)

def AbsoluteCoreUpperEventually (F : Source) (K : ℕ → ℕ)
    (S B : ℕ → ℝ) : Prop :=
  EventuallyEven (fun N => |completeCore F K S N| ≤ (1 / 30) * B N)

/-- Known ordinary-side inputs remain visible parameters. This structure is
not an assertion that the analytic inputs of the paper have been formalized. -/
structure OrdinaryClosureInputs (F : Source) (K : ℕ → ℕ)
    (S B : ℕ → ℝ) (s : Shell) where
  density : ℝ
  density_lower : certifiedDensity ≤ density
  error : ℕ → ℝ
  estimates : EventuallyEven (fun N =>
    0 < S N * shellLength s N ∧
    evalFPrimePair F N = density * (S N * shellLength s N) -
      Real.log N * completeCore F K S N + error N ∧
    evalFPrimePair F N ≤ primePairMass s N ∧
    Real.log N * B N ≤ (1 + 1 / 10000) * (S N * shellLength s N) ∧
    -(1 / 10000) * (S N * shellLength s N) ≤ error N)

theorem represents_of_positive_mass (s : Shell) (N : ℕ)
    (h : 0 < primePairMass s N) : Represents N := by
  classical
  by_contra hn
  have hzero : primePairMass s N = 0 := by
    unfold primePairMass
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨hrange, _, hprime, hprime'⟩ := Finset.mem_filter.mp hp
    have hpN := (Finset.mem_Ico.mp hrange).2
    exact (hn ⟨p, N-p, hprime, hprime', by omega⟩).elim
  linarith

theorem absolute_core_implies_one_sided_eventually
    (F : Source) (K : ℕ → ℕ) (S B : ℕ → ℝ)
    (hcore : AbsoluteCoreUpperEventually F K S B) :
    CoreUpperEventually F K S B := by
  exact EventuallyEven.mono hcore (fun N hN =>
    (le_abs_self (completeCore F K S N)).trans hN)

/-- The main assembly is conditional on the explicit ordinary interface and
the separate open core upper bound. No absolute budget or delta is used. -/
theorem core_upper_implies_eventual_prime_pairs
    (F : Source) (K : ℕ → ℕ) (S B : ℕ → ℝ) (s : Shell)
    (known : OrdinaryClosureInputs F K S B s)
    (hcore : CoreUpperEventually F K S B) :
    EventuallyEven (fun N =>
      (1 / 5 : ℝ) * (S N * shellLength s N) ≤ primePairMass s N ∧
      0 < primePairMass s N ∧ Represents N) := by
  obtain ⟨N₀, hall⟩ := EventuallyEven.and known.estimates hcore
  refine ⟨N₀, ?_⟩
  intro N hN he
  obtain ⟨⟨hP, hledger, hminorant, hnorm, herr⟩, hbudget⟩ := hall N hN he
  have hlo := scalar_one_fifth_one_sided (primePairMass s N) (evalFPrimePair F N)
    (S N * shellLength s N) (Real.log N) (B N) (completeCore F K S N)
    known.density (known.error N)
    (Real.log_natCast_nonneg N) hP.le hledger hminorant
    known.density_lower hnorm herr hbudget
  have hpos : 0 < primePairMass s N :=
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 5) hP).trans_le hlo
  exact ⟨hlo, hpos, represents_of_positive_mass s N hpos⟩

theorem absolute_core_implies_eventual_prime_pairs
    (F : Source) (K : ℕ → ℕ) (S B : ℕ → ℝ) (s : Shell)
    (known : OrdinaryClosureInputs F K S B s)
    (hcore : AbsoluteCoreUpperEventually F K S B) :
    EventuallyEven (fun N =>
      (1 / 5 : ℝ) * (S N * shellLength s N) ≤ primePairMass s N ∧
      0 < primePairMass s N ∧ Represents N) :=
  core_upper_implies_eventual_prime_pairs F K S B s known
    (absolute_core_implies_one_sided_eventually F K S B hcore)

end GoldbachChowla
