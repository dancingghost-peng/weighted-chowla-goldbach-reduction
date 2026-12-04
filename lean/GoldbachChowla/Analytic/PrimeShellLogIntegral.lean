import GoldbachChowla.Analytic.PrimeShellProfile

/-! Exact comparison of the actual shell integral with the endpoint
logarithmic integral used by the ordinary prime-counting BV theorem. -/
set_option autoImplicit false
noncomputable section
open Filter MeasureTheory

namespace GoldbachChowla

def primeLogIntegral (x : ℝ) : ℝ :=
  2/Real.log 2 + ∫ t in (2 : ℝ)..x, 1/Real.log t

theorem primeLogIntegral_shell_difference (s : Shell) (N : ℕ)
    (hl : 2 ≤ ⌊s.left*N⌋₊) :
    primeLogIntegral (⌊s.right*N⌋₊ : ℝ) - primeLogIntegral (⌊s.left*N⌋₊ : ℝ) =
      primeShellProfile s N := by
  have hlr : (2 : ℝ) ≤ (⌊s.left*N⌋₊ : ℝ) := by exact_mod_cast hl
  have hab : (⌊s.left*N⌋₊ : ℝ) ≤ (⌊s.right*N⌋₊ : ℝ) := by
    exact_mod_cast Nat.floor_le_floor
      (mul_le_mul_of_nonneg_right s.left_lt_right.le (Nat.cast_nonneg N : (0 : ℝ) ≤ N))
  have h2L := inv_log_intervalIntegrable (by norm_num : (1 : ℝ) < 2) hlr
  have hLR := inv_log_intervalIntegrable (by linarith : (1 : ℝ) < ⌊s.left*N⌋₊) hab
  have hadd := intervalIntegral.integral_add_adjacent_intervals h2L hLR
  dsimp [primeLogIntegral,primeShellProfile]
  linarith only [hadd]

theorem eventually_primeShell_left_floor_ge_two (s : Shell) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ ⌊s.left*N⌋₊ := by
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  filter_upwards [hcast.eventually_ge_atTop (2/s.left)] with N hN
  have hleft : (2 : ℝ) ≤ s.left*N := by
    simpa only [mul_comm] using (div_le_iff₀ s.left_pos).mp hN
  exact Nat.le_floor hleft

theorem eventually_wheelProgressionErrorSum_le_prime_prefix (s : Shell) :
    ∀ᶠ N : ℕ in atTop, ∀ (a r Q : ℕ) (E : ℕ → ℝ),
      (∀ d ∈ Finset.Icc 1 Q, 0 ≤ E d) →
      (∀ d ∈ (wheelModulus a N).divisors,
        d.Coprime N → ArithmeticFunction.cardDistinctFactors d ≤ r → d ≤ Q) →
      (∀ d ∈ Finset.Icc 1 Q, d.Coprime N → ∀ x ≤ N,
        |(primeProgressionPrefixCount x d N : ℝ) -
          primeLogIntegral x/(d.totient : ℝ)| ≤ E d) →
      wheelProgressionErrorSum s a N r (primeShellProfile s N) ≤
        2 * ∑ d ∈ Finset.Icc 1 Q, E d := by
  filter_upwards [eventually_primeShell_left_floor_ge_two s,
    eventually_ge_atTop (1 : ℕ)] with N hl hN
  intro a r Q E hE hQ hprefix
  rw [← primeLogIntegral_shell_difference s N hl]
  exact wheelProgressionErrorSum_le_prefix s a N r Q (by omega)
    (fun x : ℕ => primeLogIntegral x) E hE hQ hprefix

end GoldbachChowla
