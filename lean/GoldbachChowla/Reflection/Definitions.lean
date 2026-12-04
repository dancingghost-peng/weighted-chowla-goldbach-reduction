import GoldbachChowla.Basic.Arithmetic
import GoldbachChowla.Basic.Shell
import GoldbachChowla.Basic.EventuallyEven
import Mathlib.Data.Nat.ModEq

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

abbrev Source := ℕ → ℕ → ℝ

def unitModuli (K N : ℕ) : Finset ℕ :=
  (Finset.Ico 1 K).filter (fun k => k.Coprime N)

def center (F : Source) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico 1 N, F N n * muR (N-n)

def hit (F : Source) (N k : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ico 1 N).filter (fun n => k ∣ N-n), F N n * muR (N-n)

def row (F : Source) (N k : ℕ) : ℝ :=
  hit F N k - center F N / (Nat.totient k : ℝ)

def rawRow (F : Source) (N k : ℕ) : ℝ := muR k * Real.log k * hit F N k

def signedRows (F : Source) (K N : ℕ) : ℝ :=
  ∑ k ∈ unitModuli K N, muR k * Real.log k * row F N k

def centerCoefficient (K N : ℕ) : ℝ :=
  ∑ k ∈ unitModuli K N, muR k * Real.log k / (Nat.totient k : ℝ)

def rawSmall (F : Source) (K N : ℕ) : ℝ :=
  ∑ k ∈ unitModuli K N, rawRow F N k

def nonunitSmall (F : Source) (K N : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Ico 1 K).filter (fun k => ¬ k.Coprime N), rawRow F N k

def largeTail (F : Source) (K N : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Ico 1 N).filter (fun k => K ≤ k), rawRow F N k

def completeCore (F : Source) (K : ℕ → ℕ) (S : ℕ → ℝ) (N : ℕ) : ℝ :=
  (S N * center F N - signedRows F (K N) N) / Real.log N

def evalFPrimePair (F : Source) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico 1 N, F N n * primeWeight (N-n)

def primePairMass (s : Shell) (N : ℕ) : ℝ := by
  classical
  exact ∑ p ∈ (Finset.Ico 1 N).filter (fun p => shellMem s N p ∧ p.Prime ∧ (N-p).Prime),
    Real.log p * Real.log (N-p : ℕ)

def UnitSupport (F : Source) : Prop := ∀ N n, ¬ n.Coprime N → F N n = 0

end GoldbachChowla
