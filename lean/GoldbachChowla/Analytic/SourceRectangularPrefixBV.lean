import GoldbachChowla.Analytic.SourcePrimeProductPrefixDiscrepancy
import GoldbachChowla.Analytic.SourceLowConductorPrefixes
import GoldbachChowla.Analytic.SourceHighPrefixDyadic
import GoldbachChowla.Analytic.SourceBVScalarPrecision

/-! Maximal-prefix BV for the literal grouped-prime rectangle.
The target and cofactor masks, prime multiplicities and original unit
sample are retained. Geometry is uniform across the varying fine boxes.
This is a rectangle theorem; the actual finite-label source grid is a
separate application and is not assumed proved here. -/

set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Classical
open BombieriVinogradov

namespace GoldbachChowla

set_option maxHeartbeats 1000000 in
/-- A fixed logarithmic modulus cutoff works uniformly for all actual
prime-product rectangles satisfying the displayed containing geometry.
There is no caller-supplied BV, SW, mass or character estimate. -/
theorem sourcePrimeProductPrefixBV_nat (k p : ℕ) (B σ : ℝ)
    (hB : 2 ≤ B) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ Q Na U a b : ℕ, ∀ (I : Fin k → Finset ℕ) (P : (Fin k → ℕ) → Prop),
      (Q : ℝ) ≤ Real.sqrt N/(Real.log N)^(p+10) →
      0 < Na → 0 < U → a ≤ b → b ≤ U → (N : ℝ)^σ ≤ U →
      Na*U ≤ 2*N →
      Real.sqrt (Na : ℝ)*Real.sqrt U ≤ B*Real.sqrt N →
      Real.sqrt (Na : ℝ)+Real.sqrt U ≤ B*(N : ℝ)^(1/2-σ) →
      (∑ q ∈ Finset.Icc 1 Q,
        sourcePrimeProductPrefixDiscrepancyMax I P N (Finset.Ioc a b) N 0 0 Na U q) ≤
          C*N/(Real.log N)^p := by
  let D := p+10
  let H := D+p+4
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  obtain ⟨Chi, hChi, hhigh⟩ := sourceBV_prefixRaw_log_precision k p B σ hB1 hσ
  obtain ⟨Csw, hCsw, hlow⟩ := sourceLowCofactorPrimeProductPrefixMean_precision
    σ D H hσ (by dsimp [H, D]; omega)
  let Clo : ℝ := 4*(k.factorial : ℝ)*Csw*B
  have hκ : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hClo : 0 < Clo := by dsimp [Clo]; positivity
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨Clo+Chi, by positivity, ?_⟩
  filter_upwards [hhigh, hlow, hlog.eventually_ge_atTop 1, eventually_ge_atTop (4 : ℕ)]
    with N hh hl hL hN
  intro Q Na U a b I P hQ hNa hU hab hbU hNU hprod hS hT
  have hLp : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hL
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hQN : Q ≤ N := by
    have hpow : 1 ≤ (Real.log (N : ℝ))^(p+10) := one_le_pow₀ hL
    have hdiv : Real.sqrt (N : ℝ)/(Real.log N)^(p+10) ≤ Real.sqrt N := by
      apply (div_le_iff₀ (pow_pos hLp _)).mpr
      exact le_mul_of_one_le_right (Real.sqrt_nonneg _) hpow
    have hsqrt : Real.sqrt (N : ℝ) ≤ N := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨hNp.le, ?_⟩
      have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      nlinarith
    exact_mod_cast hQ.trans (hdiv.trans hsqrt)
  have hprodR : (Na : ℝ)*U ≤ B*N := by
    have hp : (Na : ℝ)*U ≤ 2*N := by exact_mod_cast hprod
    exact hp.trans (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg N))
  have hMR : ((2*N : ℕ) : ℝ) ≤ B*N := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hlo := hl U Q a b N 0 Na hQN hNU hab hbU
    (by intro m hm; have := (Finset.mem_Icc.mp hm).1; omega) k I P
  have hratio := sourceBV_log_quotient_precision N H p (D+2) hL
    (by dsimp [H, D]; omega)
  have hloprec :
      sourceLowCofactorPrimeProductPrefixMean I P N Q D (Finset.Ioc a b) N 0 Na U ≤
        Clo*N/(Real.log N)^p := by
    calc
      _ ≤ 4*(k.factorial : ℝ)*Csw*((Na : ℝ)*U)*(Real.log N)^(D+2)/(Real.log N)^H := hlo
      _ ≤ 4*(k.factorial : ℝ)*Csw*(B*N)*(Real.log N)^(D+2)/(Real.log N)^H := by gcongr
      _ = Clo*((N : ℝ)*(Real.log N)^(D+2)/(Real.log N)^H) := by dsimp [Clo]; ring
      _ ≤ Clo*((N : ℝ)/(Real.log N)^p) :=
        mul_le_mul_of_nonneg_left hratio hClo.le
      _ = _ := by ring
  have hthreshold : 0 < logConductorThreshold N D := (sourceBV_threshold_lower N D hL).2
  have hhi := sourceHighCofactorPrimeProductPrefixMean_le_explicit I P N Q D hQN hthreshold
    (Finset.Ioc a b) N Na U (2*N) hNa hU (by omega) (by omega) hprod
  have hhiraw :
      sourceHighCofactorPrimeProductPrefixMean I P N Q D (Finset.Ioc a b) N 0 0 Na U ≤
        sourceBVHighPrefixRawBound k N Q D Na U (2*N) := by
    apply hhi.trans_eq
    unfold sourceBVHighPrefixRawBound sourcePrefixKernelFactor
    ring
  have hhiprec :
      sourceHighCofactorPrimeProductPrefixMean I P N Q D (Finset.Ioc a b) N 0 0 Na U ≤
        Chi*N/(Real.log N)^p :=
    hhiraw.trans (hh Q Na U (2*N) hQN hQ hS hT hprodR (by omega) hMR)
  have hsplit := sourcePrimeProductPrefixDiscrepancyMax_sum_le_low_high_zero I P N N Q D
    (Finset.Ioc a b) Na U
  change (∑ q ∈ Finset.Icc 1 Q,
      sourcePrimeProductPrefixDiscrepancyMax I P N (Finset.Ioc a b) N 0 0 Na U q) ≤
    sourceLowCofactorPrimeProductPrefixMean I P N Q D (Finset.Ioc a b) N 0 Na U +
      sourceHighCofactorPrimeProductPrefixMean I P N Q D (Finset.Ioc a b) N 0 0 Na U at hsplit
  calc
    _ ≤ _ := hsplit
    _ ≤ Clo*N/(Real.log N)^p+Chi*N/(Real.log N)^p := add_le_add hloprec hhiprec
    _ = _ := by ring

end GoldbachChowla
