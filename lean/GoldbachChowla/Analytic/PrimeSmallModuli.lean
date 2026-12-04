import GoldbachChowla.Analytic.ClassicalPrimeDistribution
import GoldbachChowla.Analytic.ElementaryAsymptotics

/-! Prime distribution for every fixed logarithmic range of moduli,
deduced from the actual unconditional maximal-prefix prime BV theorem.
The interval endpoints remain arbitrary. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace GoldbachChowla

theorem eventually_log_moduli_le_classical_BV_cutoff (D B : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, (q : ℝ) ≤ (Real.log N)^D →
      q ≤ BombieriVinogradov.modulusCutoff N B := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_log_pow_le_sqrt ⌈D+B⌉₊,
    hlog.eventually_ge_atTop 1] with N hbound hL
  intro q hq
  have hLpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hL
  have hp : (Real.log (N : ℝ))^(D+B) ≤ (Real.log N)^⌈D+B⌉₊ := by
    simpa only [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le hL (Nat.le_ceil (D+B))
  have hprod : (Real.log (N : ℝ))^D * (Real.log N)^B ≤ (N : ℝ)^(1/2 : ℝ) := by
    rw [← Real.rpow_add hLpos]
    rw [← Real.sqrt_eq_rpow]
    exact hp.trans hbound
  apply Nat.le_floor
  exact hq.trans ((le_div_iff₀ (Real.rpow_pos_of_pos hLpos B)).mpr hprod)

theorem primeAPMaxError_le_prefixMax_of_le {N y q : ℕ} (hy : y ≤ N) :
    BombieriVinogradov.primeAPMaxError y q ≤
      BombieriVinogradov.primeAPPrefixMaxError N q := by
  unfold BombieriVinogradov.primeAPPrefixMaxError
  apply Finset.le_max'
  exact Finset.mem_image.mpr ⟨y,Finset.mem_range.mpr (by omega),rfl⟩

theorem primeSmallModuli_prefix_precision (D H : ℝ) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ (Real.log N)^D → ∀ y : ℕ, y ≤ N → ∀ a : ℕ,
        a ∈ BombieriVinogradov.unitResidues q →
        |BombieriVinogradov.primeAPError y q a| ≤ C*N/(Real.log N)^H := by
  obtain ⟨B,hB,C,hC,hbv⟩ := BombieriVinogradov.standard_form H hH
  refine ⟨C,hC,?_⟩
  filter_upwards [hbv,eventually_log_moduli_le_classical_BV_cutoff D B,
    eventually_ge_atTop (2 : ℕ)] with N hbvN hcut hN
  intro q hqpos hq y hy a ha
  have hqcut := hcut q hq
  have hsingle : BombieriVinogradov.primeAPPrefixMaxError N q ≤
      ∑ d ∈ Finset.Icc 1 (BombieriVinogradov.modulusCutoff N B),
        BombieriVinogradov.primeAPPrefixMaxError N d := by
    apply Finset.single_le_sum
    · intro d _
      exact BombieriVinogradov.primeAPPrefixMaxError_nonneg N d
    · exact Finset.mem_Icc.mpr ⟨hqpos,hqcut⟩
  exact (BombieriVinogradov.abs_primeAPError_le_max ha).trans
    ((primeAPMaxError_le_prefixMax_of_le hy).trans (hsingle.trans (hbvN hN)))

theorem primeSmallModuli_interval_precision (D H : ℝ) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ (Real.log N)^D → ∀ l u : ℕ, l ≤ N → u ≤ N → ∀ a : ℕ,
        a ∈ BombieriVinogradov.unitResidues q →
        |((BombieriVinogradov.primesInAP u q a : ℝ)-
            (BombieriVinogradov.primesInAP l q a : ℝ))-
          (BombieriVinogradov.logIntegral u-BombieriVinogradov.logIntegral l)/
            (q.totient : ℝ)| ≤ C*N/(Real.log N)^H := by
  obtain ⟨C,hC,hprefix⟩ := primeSmallModuli_prefix_precision D H hH
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hprefix] with N hN
  intro q hqpos hq l u hl hu a ha
  have hlbound := hN q hqpos hq l hl a ha
  have hubound := hN q hqpos hq u hu a ha
  have heq : ((BombieriVinogradov.primesInAP u q a : ℝ)-
      (BombieriVinogradov.primesInAP l q a : ℝ))-
      (BombieriVinogradov.logIntegral u-BombieriVinogradov.logIntegral l)/(q.totient : ℝ) =
      BombieriVinogradov.primeAPError u q a-BombieriVinogradov.primeAPError l q a := by
    unfold BombieriVinogradov.primeAPError
    ring
  rw [heq]
  calc
    _ ≤ |BombieriVinogradov.primeAPError u q a|+|BombieriVinogradov.primeAPError l q a| := abs_sub _ _
    _ ≤ C*N/(Real.log N)^H+C*N/(Real.log N)^H := add_le_add hubound hlbound
    _ = _ := by ring

end GoldbachChowla
