import GoldbachChowla.Analytic.PrimeShellLogIntegral
import GoldbachChowla.Analytic.WheelBonferroniTailModuli
import ErdosStraus.BombieriVinogradov.Assembly

/-! Draft integration of the independently verified classical prime-counting
BV theorem with the actual wheel error sum. The target residue is first
reduced modulo the modulus; no new analytic premise is introduced. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open Filter

namespace GoldbachChowla

theorem primeLogIntegral_eq_classical (x : ℝ) :
    primeLogIntegral x = BombieriVinogradov.logIntegral x := rfl

theorem primeProgressionPrefixCount_eq_classical (x d N : ℕ) :
    primeProgressionPrefixCount x d N = BombieriVinogradov.primesInAP x d (N%d) := by
  simp only [primeProgressionPrefixCount, BombieriVinogradov.primesInAP,
    Nat.ModEq, Nat.mod_mod]
  rfl

theorem target_mod_mem_classical_units (N d : ℕ) (hd : 0 < d) (hc : d.Coprime N) :
    N%d ∈ BombieriVinogradov.unitResidues d := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr (Nat.mod_lt N hd), ?_⟩
  apply Nat.coprime_iff_gcd_eq_one.mpr
  rw [← Nat.gcd_rec d N]
  exact Nat.coprime_iff_gcd_eq_one.mp hc

theorem primePrefix_error_le_classical (N x d : ℕ) (hd : 0 < d)
    (hc : d.Coprime N) (hx : x ≤ N) :
    |(primeProgressionPrefixCount x d N : ℝ)-primeLogIntegral x/(d.totient : ℝ)| ≤
      BombieriVinogradov.primeAPPrefixMaxError N d := by
  have hunit := target_mod_mem_classical_units N d hd hc
  have hpoint := BombieriVinogradov.abs_primeAPError_le_max (x := x) hunit
  have hprefix : BombieriVinogradov.primeAPMaxError x d ≤
      BombieriVinogradov.primeAPPrefixMaxError N d := by
    unfold BombieriVinogradov.primeAPPrefixMaxError
    apply Finset.le_max'
    apply Finset.mem_image.mpr
    exact ⟨x, Finset.mem_range.mpr (by omega), rfl⟩
  rw [primeProgressionPrefixCount_eq_classical, primeLogIntegral_eq_classical]
  exact hpoint.trans hprefix

theorem eventually_wheel_moduli_le_classical_BV_cutoff (a D : ℕ) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ,
      d ∣ wheelModulus a N →
      ArithmeticFunction.cardDistinctFactors d ≤ wheelBonferroniOrder D N+1 →
      d ≤ BombieriVinogradov.modulusCutoff N B := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_wheelBonferroni_modulus_range a D ⌈B⌉₊,
    hlog.eventually_ge_atTop 1] with N hmod hL
  intro d hd hr
  have hb := wheel_divisor_le_cutoff_pow a N d (wheelBonferroniOrder D N+1) hd hr
  have hdR : (d : ℝ) ≤ ((max 1 ⌊wheelLimit a N⌋₊ : ℕ) : ℝ)^
      (wheelBonferroniOrder D N+1) := by exact_mod_cast hb
  have hceil : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
  have hpow := Real.rpow_le_rpow_of_exponent_le hL hceil
  rw [Real.rpow_natCast] at hpow
  have hLpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hL
  have hquot : Real.sqrt N/(Real.log N)^⌈B⌉₊ ≤
      (N : ℝ)^(1/2 : ℝ)/(Real.log N)^B := by
    rw [← Real.sqrt_eq_rpow]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg N)
      (Real.rpow_pos_of_pos hLpos B) hpow
  exact Nat.le_floor ((hdR.trans hmod).trans hquot)

/-- Every prescribed logarithmic precision for the actual finite wheel
progression error sum, uniformly over all truncations below the selected
adjacent upper order. -/
theorem eventually_wheelProgressionErrorSum_classical_BV
    (s : Shell) (a D : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ j : ℕ,
      j ≤ wheelBonferroniOrder D N+1 →
      wheelProgressionErrorSum s a N j (primeShellProfile s N) ≤
        C*(N : ℝ)/(Real.log N)^A := by
  obtain ⟨B, _, C, hC, hbv⟩ := BombieriVinogradov.standard_form A hA
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [hbv, eventually_wheel_moduli_le_classical_BV_cutoff a D B,
    eventually_wheelProgressionErrorSum_le_prime_prefix s,
    Filter.eventually_ge_atTop (2 : ℕ)] with N hbvN hmod htransfer hN
  intro j hj
  have herr := htransfer a j (BombieriVinogradov.modulusCutoff N B)
    (BombieriVinogradov.primeAPPrefixMaxError N)
    (fun d _ => BombieriVinogradov.primeAPPrefixMaxError_nonneg N d)
    (fun d hd _ horder => hmod d (Nat.dvd_of_mem_divisors hd) (horder.trans hj))
    (fun d hd hc x hx => primePrefix_error_le_classical N x d
      (Finset.mem_Icc.mp hd).1 hc hx)
  calc
    _ ≤ 2*∑ d ∈ Finset.Icc 1 (BombieriVinogradov.modulusCutoff N B),
        BombieriVinogradov.primeAPPrefixMaxError N d := herr
    _ ≤ 2*(C*(N : ℝ)/(Real.log N)^A) :=
      mul_le_mul_of_nonneg_left (hbvN hN) (by norm_num)
    _ = _ := by ring

end GoldbachChowla
