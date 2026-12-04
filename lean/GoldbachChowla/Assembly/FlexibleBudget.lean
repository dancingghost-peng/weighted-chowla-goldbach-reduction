import GoldbachChowla.Assembly.ActualObjects

/-! Scalar and eventual closure for a variable reflected-core budget.

The actual ordinary bounds remain explicit premises.  In particular, this
module proves no ordinary ledger lower bound or reflected-core estimate.
The original public `1/30` budget theorem is retained in `ActualObjects`.
-/
set_option autoImplicit false
noncomputable section

namespace GoldbachChowla

/-- A budget factor `b` yields any coefficient `κ` below the certified
density after paying the fixed ordinary normalization and ledger errors. -/
theorem scalar_flexible_budget_one_sided
    (RPP RF P logScale B core density err b κ : ℝ)
    (hL : 0 ≤ logScale) (hP : 0 ≤ P) (hb : 0 ≤ b)
    (hledger : RF = density * P - logScale * core + err)
    (hminorant : RF ≤ RPP)
    (hcertificate : certifiedDensity ≤ density)
    (hnormalization : logScale * B ≤ (1 + 1 / 10000) * P)
    (herror : -(1 / 10000) * P ≤ err)
    (hcore : core ≤ b * B)
    (hmargin : κ ≤ certifiedDensity - b * (1 + 1 / 10000) - 1 / 10000) :
    κ * P ≤ RPP := by
  have hl := mul_le_mul_of_nonneg_left hcore hL
  have hn := mul_le_mul_of_nonneg_left hnormalization hb
  have hc := mul_le_mul_of_nonneg_right hcertificate hP
  have hm := mul_le_mul_of_nonneg_right hmargin hP
  have heq : logScale * (b * B) = b * (logScale * B) := by ring
  rw [heq] at hl
  nlinarith only [hl, hn, hc, hm, hledger, hminorant, herror]

/-- The existing ordinary interface also supports a variable core budget.
A positive resulting coefficient supplies both positive mass and a prime pair. -/
theorem core_flexible_budget_implies_eventual_prime_pairs
    (F : Source) (K : ℕ → ℕ) (S B : ℕ → ℝ) (s : Shell)
    (known : OrdinaryClosureInputs F K S B s) (b κ : ℝ)
    (hb : 0 ≤ b) (hκ : 0 < κ)
    (hmargin : κ ≤ certifiedDensity - b * (1 + 1 / 10000) - 1 / 10000)
    (hcore : EventuallyEven (fun N => completeCore F K S N ≤ b * B N)) :
    EventuallyEven (fun N =>
      κ * (S N * shellLength s N) ≤ primePairMass s N ∧
      0 < primePairMass s N ∧ Represents N) := by
  obtain ⟨N₀, hall⟩ := EventuallyEven.and known.estimates hcore
  refine ⟨N₀, ?_⟩
  intro N hN he
  obtain ⟨⟨hP, hledger, hminorant, hnorm, herr⟩, hbudget⟩ := hall N hN he
  have hlo := scalar_flexible_budget_one_sided (primePairMass s N) (evalFPrimePair F N)
    (S N * shellLength s N) (Real.log N) (B N) (completeCore F K S N)
    known.density (known.error N) b κ
    (Real.log_natCast_nonneg N) hP.le hb hledger hminorant
    known.density_lower hnorm herr hbudget hmargin
  have hpos : 0 < primePairMass s N := (mul_pos hκ hP).trans_le hlo
  exact ⟨hlo, hpos, represents_of_positive_mass s N hpos⟩

/-- Actual arithmetic specialization. The ordinary bounds and the chosen
one-sided reflected budget are explicit, independent hypotheses. -/
theorem actual_reduction_of_flexible_budget (s : Shell) (p : FixedParameters)
    (b κ : ℝ) (bounds : ActualOrdinaryBounds s p)
    (hb : 0 ≤ b) (hκ : 0 < κ)
    (hmargin : κ ≤ certifiedDensity - b * (1 + 1 / 10000) - 1 / 10000)
    (hcore : EventuallyEven (fun N => actualCore s p N ≤ b * actualBudget s p N)) :
    EventuallyEven (fun N =>
      κ * mainScale s N ≤ primePairMass s N ∧
      0 < primePairMass s N ∧ Represents N) := by
  apply core_flexible_budget_implies_eventual_prime_pairs (actualSource s)
    (cutoff p.cutoffPow) singularSeries (actualBudget s p) s
    (actualOrdinaryInputs s p bounds) b κ hb hκ hmargin
  simpa only [actualCore] using hcore

theorem certifiedDensity_one_fifth_budget_margin :
    (1 / 30 : ℝ) < certifiedDensity - (1 / 5) * (1 + 1 / 10000) - 1 / 10000 := by
  norm_num [certifiedDensity]

/-- A reflected budget of one fifth still gives positive prime-pair mass
under the current actual ordinary bounds. -/
theorem actual_one_fifth_budget_implies_one_thirtieth
    (s : Shell) (p : FixedParameters) (bounds : ActualOrdinaryBounds s p)
    (hcore : EventuallyEven (fun N => actualCore s p N ≤ actualBudget s p N / 5)) :
    EventuallyEven (fun N =>
      (1 / 30 : ℝ) * mainScale s N ≤ primePairMass s N ∧
      0 < primePairMass s N ∧ Represents N) := by
  apply actual_reduction_of_flexible_budget s p (1 / 5) (1 / 30) bounds
    (by norm_num) (by norm_num) (le_of_lt certifiedDensity_one_fifth_budget_margin)
  apply EventuallyEven.mono hcore
  intro N hN
  simpa [div_eq_mul_inv, mul_comm] using hN

end GoldbachChowla
