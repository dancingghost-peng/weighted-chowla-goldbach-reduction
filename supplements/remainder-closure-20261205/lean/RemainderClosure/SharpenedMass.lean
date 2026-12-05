import RemainderClosure.NativeResidualClosure

/-! The sharper arithmetic mass follows from the existing actual composite-loss
certificate, prime theta bound and target-unit deletion. It proves no remainder
or paid-cost bound and does not use a continuous source-profile equality. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Topology

namespace GoldbachChowla.RemainderClosure

open Filter Finset Real Asymptotics

def leanMassDensity : ℝ := 23650126254228 / (10 ^ 14 : ℝ)

/-- An unconditional mass lower bound for the literal base-library source. -/
theorem actual_lean_mass_lower (s : Shell) : ActualMassLowerAt s leanMassDensity := by
  intro ε hε
  apply eventuallyEven_of_atTop
  let η := ε / 4
  have hη : 0 < η := by dsimp [η]; positivity
  filter_upwards [unprojectedCompositeLoss_certificate_eventually_le s hη,
    sourceShell_prime_log_mass_lower s hη,
    source_prime_unit_deletion_eventually_small s hη,
    eventually_ge_atTop (1 : ℕ)] with N hloss hprime hdelete hN
  have hlen : 0 ≤ shellLength s N := (shellLength_pos s (by omega)).le
  have hunit := actualSource_mass_lower_of_unprojected s N (by omega)
  rw [← actual_plainMass_eq_Icc s N, unprojectedSource_sum_eq_prime_sub_loss] at hunit
  have hidentity : leanMassDensity =
      1 - 76349873745772 / (10 ^ 14 : ℝ) := by norm_num [leanMassDensity]
  have hcoeff : leanMassDensity - ε ≤
      1 - 76349873745772 / (10 ^ 14 : ℝ) - 3 * η := by
    dsimp [η]
    rw [hidentity]
    linarith only [hε]
  have hscale := mul_le_mul_of_nonneg_right hcoeff hlen
  nlinarith only [hunit, hloss, hprime, hdelete, hscale]

theorem leanMassDensity_improves_certified : certifiedDensity < leanMassDensity := by
  norm_num [certifiedDensity, leanMassDensity]

/-- The mass input is supplied internally. The actual paid and remaining-core
upper bounds are still explicit hypotheses at the same fixed cutoff. -/
theorem goldbach_of_lean_mass_native_residual_upper (s : Shell) :
    ∃ c0 : ℕ, ∀ p : FixedParameters, c0 ≤ p.cutoffPow →
      ∀ (paid : ℕ → ℝ) (a r : ℝ),
        ScaledUpperAt s paid a →
        EventuallyEven (fun N =>
          actualResidual s p paid N ≤ r * mainScale s N / Real.log N) →
        a + r < leanMassDensity →
        EventuallyEven (fun N =>
          ((leanMassDensity - a - r) / 2) * mainScale s N ≤ primePairMass s N ∧
          0 < primePairMass s N ∧ Represents N) :=
  goldbach_of_native_residual_upper s leanMassDensity (actual_lean_mass_lower s)

end GoldbachChowla.RemainderClosure