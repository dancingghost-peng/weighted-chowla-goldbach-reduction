import GoldbachChowla.Analytic.SourceBVLogBounds

/-! Uniform scalar payments for the actual maximal-prefix high-conductor
bound. The displayed expression is the literal large-sieve main bound
and its Perron remainder, not an assumed BV estimate. -/

set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators
open BombieriVinogradov

namespace GoldbachChowla

def sourceBVHighPrefixRawBound (k N Q D Na Nb M : ℕ) : ℝ :=
  (1 / 2 + (14 * Real.log M + 4) / Real.pi) *
    (conductorHarmonicFactor Q ^ 2 *
      ((k.factorial : ℝ) * Real.sqrt Na * Real.sqrt Nb) *
        sourceHighConductorScalarBound N Q D Na Nb) +
    (48 / (Real.pi * M)) * (k.factorial : ℝ) * Na * Nb * Q *
      conductorHarmonicFactor Q ^ 2

set_option maxHeartbeats 1000000 in
theorem sourceBV_oldHigh_bound (k N Q D Na Nb : ℕ) (B σ : ℝ)
    (hN : 4 ≤ N) (hQ : Q ≤ N) (hL : 1 ≤ Real.log (N : ℝ))
    (hB : 1 ≤ B)
    (hS : Real.sqrt (Na : ℝ) * Real.sqrt Nb ≤ B * Real.sqrt N)
    (hT : Real.sqrt (Na : ℝ) + Real.sqrt Nb ≤ B * (N : ℝ)^(1/2-σ)) :
    conductorHarmonicFactor Q ^ 2 *
      ((k.factorial : ℝ) * Real.sqrt Na * Real.sqrt Nb) *
        sourceHighConductorScalarBound N Q D Na Nb ≤
      (16 * (k.factorial : ℝ) * B^2) * N * (Real.log N)^2 / (Real.log N)^D +
      (1536 * (k.factorial : ℝ) * B^2) * (N : ℝ)^(1-σ) * (Real.log N)^4 +
      (131072 * (k.factorial : ℝ) * B) * Real.sqrt N * Q * (Real.log N)^4 := by
  let L := Real.log (N : ℝ)
  let κ : ℝ := k.factorial
  let S := Real.sqrt (Na : ℝ) * Real.sqrt Nb
  let T := Real.sqrt (Na : ℝ) + Real.sqrt Nb
  let H := conductorHarmonicFactor Q
  let c := primitiveBilinearQFactor (4*Q)
  let R : ℝ := logConductorThreshold N D
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hB0 : 0 ≤ B := by linarith
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hS0 : 0 ≤ S := by dsimp [S]; positivity
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hH0 : 0 ≤ H := conductorHarmonicFactor_nonneg Q
  have hc0 : 0 ≤ c := zero_le_one.trans (one_le_primitiveBilinearQFactor _)
  obtain ⟨hR, hRN⟩ := sourceBV_threshold_lower N D hL
  have hRp : 0 < R := by dsimp [R]; exact_mod_cast hRN
  have hH : H^2 ≤ 4*L^2 := by
    have hh := sourceBV_harmonic_le_log N Q hQ hL
    have hs := pow_le_pow_left₀ hH0 hh 2
    dsimp [H, L] at *
    nlinarith only [hs]
  have hc : c ≤ 64*L := sourceBV_qFactor_le_log N Q hN hQ hL
  have hcsq : c^2 ≤ 4096*L^2 := by
    have hh := pow_le_pow_left₀ hc0 hc 2
    nlinarith only [hh]
  have hcount : (((Nat.log2 N + 1 : ℕ) : ℝ)) ≤ 3*L := by
    have hh := natLog2_cast_le_two_log (show 2 ≤ N by omega)
    push_cast
    change 1 ≤ L at hL
    dsimp [L]
    linarith
  have hSsq : S^2 ≤ B^2*(N : ℝ) := by
    calc
      _ ≤ (B*Real.sqrt (N : ℝ))^2 := pow_le_pow_left₀ hS0 hS 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hNp.le]
  have hpower : Real.sqrt (N : ℝ) * (N : ℝ)^(1/2-σ) = (N : ℝ)^(1-σ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNp]
    congr 1
    ring
  have h1 : H^2 * (κ*S) * (2*S/R) ≤
      (16*κ*B^2) * N * L^2 / L^D := by
    calc
      _ = 2*κ*S^2*H^2/R := by ring
      _ ≤ 2*κ*(B^2*N)*(4*L^2)/(L^D/2) := by gcongr
      _ = _ := by field_simp [hLp.ne'] <;> ring
  have h2 : H^2 * (κ*S) *
      (2*c*T*(((Nat.log2 N+1 : ℕ) : ℝ))) ≤
      (1536*κ*B^2) * (N : ℝ)^(1-σ) * L^4 := by
    calc
      _ ≤ (4*L^2)*(κ*(B*Real.sqrt N))*
          (2*(64*L)*(B*(N : ℝ)^(1/2-σ))*(3*L)) := by gcongr
      _ = (1536*κ*B^2) * (Real.sqrt N*(N : ℝ)^(1/2-σ)) * L^4 := by ring
      _ = _ := by rw [hpower]
  have h3 : H^2 * (κ*S) * (8*c^2*Q) ≤
      (131072*κ*B) * Real.sqrt N * Q * L^4 := by
    calc
      _ ≤ (4*L^2)*(κ*(B*Real.sqrt N))*(8*(4096*L^2)*Q) := by gcongr
      _ = _ := by ring
  change H^2*(κ*Real.sqrt Na*Real.sqrt Nb)*sourceHighConductorScalarBound N Q D Na Nb ≤ _
  rw [show κ*Real.sqrt Na*Real.sqrt Nb = κ*S by dsimp [S]; ring]
  unfold sourceHighConductorScalarBound
  rw [show 2*Real.sqrt Na*Real.sqrt Nb = 2*S by dsimp [S]; ring]
  change H^2*(κ*S)*(2*S/R+2*c*T*(((Nat.log2 N+1 : ℕ) : ℝ))+8*c^2*Q) ≤ _
  rw [mul_add, mul_add]
  exact add_le_add (add_le_add h1 h2) h3

set_option maxHeartbeats 1000000 in
theorem sourceBV_prefixRaw_bound (k N Q D Na Nb M : ℕ) (B σ : ℝ)
    (hN : 4 ≤ N) (hQ : Q ≤ N) (hL : 1 ≤ Real.log (N : ℝ)) (hB : 1 ≤ B)
    (hS : Real.sqrt (Na : ℝ) * Real.sqrt Nb ≤ B * Real.sqrt N)
    (hT : Real.sqrt (Na : ℝ) + Real.sqrt Nb ≤ B * (N : ℝ)^(1/2-σ))
    (hprod : (Na : ℝ)*Nb ≤ B*N) (hNM : N ≤ M) (hM : (M : ℝ) ≤ B*N) :
    sourceBVHighPrefixRawBound k N Q D Na Nb M ≤
      (40*(B+1)) *
        ((16*(k.factorial : ℝ)*B^2)*N*(Real.log N)^3/(Real.log N)^D +
          (1536*(k.factorial : ℝ)*B^2)*(N : ℝ)^(1-σ)*(Real.log N)^5 +
          (131072*(k.factorial : ℝ)*B)*Real.sqrt N*Q*(Real.log N)^5) +
      (192*(k.factorial : ℝ)*B)*Q*(Real.log N)^2 := by
  let L := Real.log (N : ℝ)
  let κ : ℝ := k.factorial
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hB0 : 0 ≤ B := by linarith
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hMp : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hcoeff : 0 ≤ 1/2+(14*Real.log (M : ℝ)+4)/Real.pi := by
    have hm1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    have hh := Real.log_nonneg hm1
    positivity
  have hkernel := sourceBV_kernelFactor_le_log N M B hB (by omega) hNM hM hL
  have hold := sourceBV_oldHigh_bound k N Q D Na Nb B σ hN hQ hL hB hS hT
  have hH : (conductorHarmonicFactor Q)^2 ≤ 4*L^2 := by
    have hh := pow_le_pow_left₀ (conductorHarmonicFactor_nonneg Q)
      (sourceBV_harmonic_le_log N Q hQ hL) 2
    nlinarith only [hh]
  have hprodM : (Na : ℝ)*Nb ≤ B*M :=
    hprod.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hNM) hB0)
  have hr : (48/(Real.pi*(M : ℝ)))*κ*Na*Nb*Q*(conductorHarmonicFactor Q)^2 ≤
      (192*κ*B)*Q*L^2 := by
    have hdiv : (Na : ℝ)*Nb/(Real.pi*M) ≤ B := by
      apply (div_le_iff₀ (mul_pos Real.pi_pos hMp)).mpr
      have hh : B*M ≤ B*(Real.pi*M) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hMp.le hpi) hB0
      exact hprodM.trans hh
    calc
      _ = 48*κ*((Na : ℝ)*Nb/(Real.pi*M))*Q*(conductorHarmonicFactor Q)^2 := by ring
      _ ≤ 48*κ*B*Q*(4*L^2) := by gcongr
      _ = _ := by ring
  unfold sourceBVHighPrefixRawBound
  have hraw0 : 0 ≤ conductorHarmonicFactor Q ^ 2 *
      ((k.factorial : ℝ)*Real.sqrt Na*Real.sqrt Nb)*
        sourceHighConductorScalarBound N Q D Na Nb := by
    have hc0 : 0 ≤ primitiveBilinearQFactor (4*Q) :=
      zero_le_one.trans (one_le_primitiveBilinearQFactor _)
    unfold sourceHighConductorScalarBound
    positivity
  have hmain := mul_le_mul hkernel hold hraw0 (by positivity : 0 ≤ 40*(B+1)*L)
  have heq : (40*(B+1)*L)*
      ((16*(k.factorial : ℝ)*B^2)*N*L^2/L^D +
        (1536*(k.factorial : ℝ)*B^2)*(N : ℝ)^(1-σ)*L^4 +
        (131072*(k.factorial : ℝ)*B)*Real.sqrt N*Q*L^4) =
      (40*(B+1))*
        ((16*(k.factorial : ℝ)*B^2)*N*L^3/L^D +
          (1536*(k.factorial : ℝ)*B^2)*(N : ℝ)^(1-σ)*L^5 +
          (131072*(k.factorial : ℝ)*B)*Real.sqrt N*Q*L^5) := by ring
  rw [heq] at hmain
  exact add_le_add hmain hr

theorem sourceBV_prefixRaw_log_precision (k p : ℕ) (B σ : ℝ)
    (hB : 1 ≤ B) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ Q Na Nb M : ℕ,
      Q ≤ N → (Q : ℝ) ≤ Real.sqrt N/(Real.log N)^(p+10) →
      Real.sqrt (Na : ℝ)*Real.sqrt Nb ≤ B*Real.sqrt N →
      Real.sqrt (Na : ℝ)+Real.sqrt Nb ≤ B*(N : ℝ)^(1/2-σ) →
      (Na : ℝ)*Nb ≤ B*N → N ≤ M → (M : ℝ) ≤ B*N →
      sourceBVHighPrefixRawBound k N Q (p+10) Na Nb M ≤ C*N/(Real.log N)^p := by
  let C : ℝ := (40*(B+1))*
    (16*(k.factorial : ℝ)*B^2+1536*(k.factorial : ℝ)*B^2+131072*(k.factorial : ℝ)*B) +
      192*(k.factorial : ℝ)*B
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hκp : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hC : 0 < C := by dsimp [C]; positivity
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨C, hC, ?_⟩
  filter_upwards [sourceBV_power_saving_log_precision σ hσ 5 p,
    hlog.eventually_ge_atTop 1, eventually_ge_atTop (4 : ℕ)] with N hpower hL hN
  intro Q Na Nb M hQN hQ hS hT hprod hNM hM
  have hmain := sourceBV_prefixRaw_bound k N Q (p+10) Na Nb M B σ
    hN hQN hL hB hS hT hprod hNM hM
  have h1 := sourceBV_log_quotient_precision N (p+10) p 3 hL (by omega)
  have h3 := sourceBV_sqrt_modulus_precision N Q (p+10) p 5 hL (by omega) hQ
  have h4' := sourceBV_sqrt_modulus_precision N Q (p+10) p 2 hL (by omega) hQ
  have hsqrt : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ N by omega))
  have h4 : (Q : ℝ)*(Real.log N)^2 ≤ N/(Real.log N)^p := by
    have hh := mul_le_mul_of_nonneg_right hsqrt (show 0 ≤ (Q : ℝ)*(Real.log N)^2 by positivity)
    nlinarith only [hh, h4']
  have ha1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 16*(k.factorial : ℝ)*B^2 by positivity)
  have ha2 := mul_le_mul_of_nonneg_left hpower (show 0 ≤ 1536*(k.factorial : ℝ)*B^2 by positivity)
  have ha3 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 131072*(k.factorial : ℝ)*B by positivity)
  have ha4 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 192*(k.factorial : ℝ)*B by positivity)
  have hh := mul_le_mul_of_nonneg_left (add_le_add (add_le_add ha1 ha2) ha3)
    (show 0 ≤ 40*(B+1) by positivity)
  dsimp only [C]
  apply hmain.trans
  convert (add_le_add hh ha4) using 1 <;> ring

end GoldbachChowla
