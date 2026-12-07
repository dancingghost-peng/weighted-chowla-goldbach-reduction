import ErdosStraus.BombieriVinogradov.Vaughan.Identity
import GoldbachChowla.Analytic.ActualSourcePrefixBV
import GoldbachChowla.Reflection.YWindowClosure

/-!
Finite Vaughan interface for the actual reflected source.
The paper proof evaluates shortBridge using existing BV and Möbius estimates.
The terminal theorem leaves this separate analytical estimate visible as
a premise, alongside the open Type II estimate.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius
open Finset BombieriVinogradov Filter
open scoped Classical

namespace GoldbachChowla.ReflectedVaughan

def rightCoeff (V k : ℕ) : ℝ :=
  ∑ e ∈ k.divisors.filter (fun e => V < e), Λ e

theorem rightCoeff_eq_zero_of_le {V k : ℕ} (hk : k ≤ V) : rightCoeff V k = 0 := by
  unfold rightCoeff
  apply Finset.sum_eq_zero
  intro e he
  obtain ⟨he, heV⟩ := Finset.mem_filter.mp he
  obtain ⟨hed, hk0⟩ := Nat.mem_divisors.mp he
  exact (Nat.not_lt_of_ge ((Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hed).trans hk) heV).elim

theorem third_as_bilinear (l U V : ℕ) :
    vaughanThird l U V =
      ∑ p ∈ l.divisorsAntidiagonal,
        (if U < p.1 then ((μ p.1 : ℤ) : ℝ) * rightCoeff V p.2 else 0) := by
  rw [Nat.sum_divisorsAntidiagonal
    (f := fun m k => if U < m then ((μ m : ℤ) : ℝ) * rightCoeff V k else 0)]
  rw [← Finset.sum_filter]
  unfold vaughanThird rightCoeff
  simp_rw [Finset.mul_sum]

theorem second_eq_neg_middle (l U V : ℕ) (hl : V < l) :
    vaughanSecond l U V = -vaughanMiddle l U V := by
  have h := vaughanFullSecondSum l V
  rw [ite_eq_right (not_le.mpr hl)] at h
  rw [← Finset.sum_filter_add_sum_filter_not (s := l.divisors)
    (p := fun d => d ≤ U)] at h
  simp only [not_le] at h
  linarith only [show vaughanMiddle l U V + vaughanSecond l U V = 0 from h]

def localDensity (s : Shell) (N l : ℕ) : ℝ :=
  if shellMem s N (N-l) ∧ l.Coprime N then
    singularSeries N * (plainMass (actualSource s) N / shellLength s N) *
      ∏ p ∈ l.primeFactors.erase 2, ((p : ℝ) - 1) / ((p : ℝ) - 2)
  else 0

def centeredBII (s : Shell) (N U V : ℕ) : ℝ :=
  ∑ n ∈ Ico 1 N, (actualSource s N n - localDensity s N (N-n)) *
    vaughanThird (N-n) U V

/-- The centered Type II term in the two actual factor variables.
The inner sum runs over factorizations (m k = N - n) satisfying both cutoffs. -/
theorem centeredBII_eq_product_sum (s : Shell) (N U V : ℕ) :
    centeredBII s N U V =
      ∑ n ∈ Ico 1 N, ∑ p ∈ (N - n).divisorsAntidiagonal.filter
        (fun p => U < p.1 ∧ V < p.2),
        ((μ p.1 : ℤ) : ℝ) * rightCoeff V p.2 *
          (actualSource s N n - localDensity s N (N - n)) := by
  unfold centeredBII
  apply sum_congr rfl
  intro n _
  rw [third_as_bilinear, mul_sum, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hm : U < p.1
  · by_cases hk : V < p.2
    · simp [hm, hk, mul_comm]
    · simp [hm, hk, rightCoeff_eq_zero_of_le (le_of_not_gt hk)]
  · simp [hm]

def shortBridge (s : Shell) (N U V : ℕ) : ℝ :=
  ∑ n ∈ Ico 1 N,
    (actualSource s N n *
      (vaughanFirst (N-n) U + vaughanSecond (N-n) U V -
        (Λ (N-n) - primeWeight (N-n))) +
      localDensity s N (N-n) * vaughanThird (N-n) U V)

theorem exact_eval_split (s : Shell) (N U V : ℕ) :
    evalFPrimePair (actualSource s) N =
      shortBridge s N U V + centeredBII s N U V := by
  unfold evalFPrimePair shortBridge centeredBII
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  rw [vaughanIdentity (N-n) U V]
  ring

/-- The first short sum with its actual source coefficients. -/
def typeIFirst (s : Shell) (N U : ℕ) : ℝ :=
  ∑ n ∈ Ico 1 N, actualSource s N n * vaughanFirst (N - n) U

/-- The second short sum before its negative sign in Vaughan's identity. -/
def typeISecond (s : Shell) (N U V : ℕ) : ℝ :=
  ∑ n ∈ Ico 1 N, actualSource s N n * vaughanMiddle (N - n) U V

def primePowerError (s : Shell) (N : ℕ) : ℝ :=
  ∑ n ∈ Ico 1 N, actualSource s N n * (Λ (N - n) - primeWeight (N - n))

def modelTypeII (s : Shell) (N U V : ℕ) : ℝ :=
  ∑ n ∈ Ico 1 N, localDensity s N (N - n) * vaughanThird (N - n) U V

/-- The paper's four terms in the short bridge. The support condition is
where the initial short von Mangoldt term vanishes. -/
theorem shortBridge_eq_arithmetic_terms (s : Shell) (N U V : ℕ)
    (hsupport : ∀ n ∈ Ico 1 N, actualSource s N n ≠ 0 → V < N - n) :
    shortBridge s N U V =
      typeIFirst s N U - typeISecond s N U V - primePowerError s N + modelTypeII s N U V := by
  unfold shortBridge typeIFirst typeISecond primePowerError modelTypeII
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro n hn
  by_cases hzero : actualSource s N n = 0
  · simp [hzero]
  · rw [second_eq_neg_middle _ _ _ (hsupport n hn hzero)]
    ring

private theorem vonMangoldt_sub_primeWeight_nonneg (n : ℕ) :
    0 ≤ Λ n - primeWeight n := by
  by_cases hp : n.Prime
  · simp [primeWeight, hp, ArithmeticFunction.vonMangoldt_apply_prime]
  · simp [primeWeight, hp]

/-- The mismatch between prime weight and von Mangoldt is paid on the
reflected interval before applying any Type II assumption. -/
theorem primePowerError_abs_le (s : Shell) (N : ℕ) :
    |primePowerError s N| ≤ sourceUniformConstant * Real.log N *
      (Chebyshev.psi N - Chebyshev.theta N) := by
  have hsum :
      (∑ l ∈ Ioc 0 N, (Λ l - primeWeight l)) = Chebyshev.psi N - Chebyshev.theta N := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
    apply sum_congr rfl
    intro l _
    by_cases hp : l.Prime
    · simp [primeWeight, hp, ArithmeticFunction.vonMangoldt_apply_prime]
    · simp [primeWeight, hp]
  unfold primePowerError
  calc
    _ ≤ ∑ n ∈ Ico 1 N, |actualSource s N n * (Λ (N - n) - primeWeight (N - n))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Ico 1 N, (sourceUniformConstant * Real.log N) *
          (Λ (N - n) - primeWeight (N - n)) := by
      apply sum_le_sum
      intro n hn
      have hDelta := vonMangoldt_sub_primeWeight_nonneg (N - n)
      rw [abs_mul, abs_of_nonneg hDelta]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [sourceUniformConstant, mul_comm] using
          actualSource_abs_le_uniform_log_target s N n hn) hDelta
    _ = (sourceUniformConstant * Real.log N) * (∑ l ∈ Ico 1 N, (Λ l - primeWeight l)) := by
      rw [← mul_sum]
      have hr := Finset.sum_Ico_reflect (fun l : ℕ => Λ l - primeWeight l)
        1 (m := N) (n := N) (by omega)
      simpa using congrArg (fun t : ℝ => sourceUniformConstant * Real.log N * t) hr
    _ ≤ sourceUniformConstant * Real.log N * (Chebyshev.psi N - Chebyshev.theta N) := by
      rw [← hsum]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg sourceUniformConstant_pos.le
        (Real.log_natCast_nonneg N))
      apply sum_le_sum_of_subset_of_nonneg
      · intro l hl
        obtain ⟨hl1, hlN⟩ := mem_Ico.mp hl
        exact mem_Ioc.mpr ⟨by omega, hlN.le⟩
      · intro l _ _
        exact vonMangoldt_sub_primeWeight_nonneg l

theorem primePowerError_eventually_small (s : Shell) (ε : ℝ) (hε : 0 < ε) :
    EventuallyEven (fun N => |primePowerError s N| ≤ ε * mainScale s N) := by
  apply eventuallyEven_of_atTop
  have hC : 0 ≤ 2 * sourceUniformConstant :=
    mul_nonneg (by norm_num) sourceUniformConstant_pos.le
  filter_upwards [eventually_N_div_log_le_mainScale s (2 * sourceUniformConstant) ε hC hε,
    eventually_log_pow_le_sqrt 3, eventually_ge_atTop (3 : ℕ)] with N hmain hlogPow hN
  have hlog := log_pos_of_three_le hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  calc
    _ ≤ sourceUniformConstant * Real.log N * (Chebyshev.psi N - Chebyshev.theta N) :=
      primePowerError_abs_le s N
    _ ≤ sourceUniformConstant * Real.log N * (2 * Real.sqrt N * Real.log N) :=
      mul_le_mul_of_nonneg_left (Chebyshev.psi_sub_theta_le hN1)
        (mul_nonneg sourceUniformConstant_pos.le hlog.le)
    _ ≤ (2 * sourceUniformConstant) * N / Real.log N := by
      apply (le_div_iff₀ hlog).mpr
      calc
        _ = (2 * sourceUniformConstant * Real.sqrt N) * (Real.log N) ^ (3 : ℕ) := by ring
        _ ≤ (2 * sourceUniformConstant * Real.sqrt N) * Real.sqrt N :=
          mul_le_mul_of_nonneg_left hlogPow (mul_nonneg hC (Real.sqrt_nonneg _))
        _ = (2 * sourceUniformConstant) * N := by
          rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    _ ≤ ε * mainScale s N := hmain

def paperCutoff (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (249 / 1000 : ℝ)⌋₊

theorem paperCutoff_eventually_below_partner (s : Shell) :
    EventuallyEven (fun N => ∀ n ∈ Ico 1 N, actualSource s N n ≠ 0 → paperCutoff N < N - n) := by
  apply eventuallyEven_of_atTop
  have hrestrict : 0 < 1 - s.right := sub_pos.mpr s.right_lt_one
  have hpow : Tendsto (fun x : ℝ => x ^ (-(751 / 1000 : ℝ))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hp := tendsto_natCast_atTop_atTop.eventually
    (hpow.eventually (gt_mem_nhds hrestrict))
  filter_upwards [hp, eventually_ge_atTop (1 : ℕ)] with N hN hNpos
  intro n hn hsrc
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hpowN : (N : ℝ) ^ (249 / 1000 : ℝ) < (1 - s.right) * N := by
    calc
      _ = (N : ℝ) ^ (-(751 / 1000 : ℝ)) * (N : ℝ) ^ (1 : ℝ) := by
        rw [← Real.rpow_add hNreal]
        congr 1
        norm_num
      _ = (N : ℝ) ^ (-(751 / 1000 : ℝ)) * N := by rw [Real.rpow_one]
      _ < _ := mul_lt_mul_of_pos_right hN hNreal
  have hfloor : (paperCutoff N : ℝ) ≤ (N : ℝ) ^ (249 / 1000 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hNreal.le _)
  have hnle := (mem_Ico.mp hn).2.le
  have hshell := (actualSource_support s N n hsrc).1.2
  have hpartner : (1 - s.right) * N ≤ ((N - n : ℕ) : ℝ) := by
    rw [Nat.cast_sub hnle]
    linarith only [hshell]
  exact_mod_cast hfloor.trans_lt (hpowN.trans_le hpartner)

/-- The three ordinary estimates used at the paper's cutoff. -/
structure PaperOrdinaryEstimates (s : Shell) : Prop where
  first : ∀ ε : ℝ, 0 < ε → EventuallyEven (fun N =>
      |typeIFirst s N (paperCutoff N) - singularSeries N * plainMass (actualSource s) N| ≤
        ε * mainScale s N)
  second : ∀ ε : ℝ, 0 < ε → EventuallyEven (fun N =>
      |typeISecond s N (paperCutoff N) (paperCutoff N)| ≤ ε * mainScale s N)
  model : ∀ ε : ℝ, 0 < ε → EventuallyEven (fun N =>
      |modelTypeII s N (paperCutoff N) (paperCutoff N)| ≤ ε * mainScale s N)

/-- Assemble the ordinary estimates. The prime-power term is controlled
without an assumption. -/
theorem paper_shortBridge_eventually_small (s : Shell) (h : PaperOrdinaryEstimates s) :
    ∀ ε : ℝ, 0 < ε → EventuallyEven (fun N =>
      |shortBridge s N (paperCutoff N) (paperCutoff N) -
        singularSeries N * plainMass (actualSource s) N| ≤ ε * mainScale s N) := by
  intro ε hε
  have hquarter : 0 < ε / 4 := by positivity
  apply EventuallyEven.mono
    ((paperCutoff_eventually_below_partner s).and
      ((h.first _ hquarter).and ((h.second _ hquarter).and
        ((primePowerError_eventually_small s _ hquarter).and (h.model _ hquarter)))))
  intro N ⟨hsupport, hfirstN, hsecondN, hprimeN, hmodelN⟩
  rw [shortBridge_eq_arithmetic_terms s N _ _ hsupport]
  have heq : typeIFirst s N (paperCutoff N) -
      typeISecond s N (paperCutoff N) (paperCutoff N) - primePowerError s N +
      modelTypeII s N (paperCutoff N) (paperCutoff N) -
      singularSeries N * plainMass (actualSource s) N =
        (typeIFirst s N (paperCutoff N) - singularSeries N * plainMass (actualSource s) N) -
        typeISecond s N (paperCutoff N) (paperCutoff N) - primePowerError s N +
        modelTypeII s N (paperCutoff N) (paperCutoff N) := by ring
  rw [heq]
  have habs := abs_add_le
    ((typeIFirst s N (paperCutoff N) - singularSeries N * plainMass (actualSource s) N) -
      typeISecond s N (paperCutoff N) (paperCutoff N) - primePowerError s N)
    (modelTypeII s N (paperCutoff N) (paperCutoff N))
  have hsub := abs_sub
    ((typeIFirst s N (paperCutoff N) - singularSeries N * plainMass (actualSource s) N) -
      typeISecond s N (paperCutoff N) (paperCutoff N))
    (primePowerError s N)
  have hsub' := abs_sub
    (typeIFirst s N (paperCutoff N) - singularSeries N * plainMass (actualSource s) N)
    (typeISecond s N (paperCutoff N) (paperCutoff N))
  linarith only [habs, hsub, hsub', hfirstN, hsecondN, hprimeN, hmodelN]

/-- The ordinary error of the original reflected ledger, centered at the
actual mass rather than a certified lower coefficient. -/
def reflectionOrdinaryError (s : Shell) (p : FixedParameters) (N : ℕ) : ℝ :=
  largeTail (actualSource s) (cutoff p.cutoffPow N) N -
    singularSeries N * plainMass (actualSource s) N +
    (singularSeries N + centerCoefficient (cutoff p.cutoffPow N) N) *
      center (actualSource s) N

theorem reflectionOrdinaryError_eventually_small (s : Shell) :
    ∃ c₀ : ℕ, ∀ p : FixedParameters, c₀ ≤ p.cutoffPow →
      ∀ ε : ℝ, 0 < ε → EventuallyEven (fun N =>
        |reflectionOrdinaryError s p N| ≤ ε * mainScale s N) := by
  obtain ⟨c₀, htail⟩ := actualSource_largeTail_log_precision_of_fullPrefixBV s
    (actualFullPrefixBV_unconditional s) 1
  refine ⟨c₀, ?_⟩
  intro p hp ε hε
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨C, hC, htailp⟩ := htail p.cutoffPow hp
  obtain ⟨N₀, htailbound⟩ := eventually_atTop.mp
    (htailp.and (eventually_N_div_log_le_mainScale s C (ε / 2) hC.le hhalf))
  have htailEven : EventuallyEven (fun N =>
      |largeTail (actualSource s) (cutoff p.cutoffPow N) N -
        singularSeries N * plainMass (actualSource s) N| ≤ (ε / 2) * mainScale s N) := by
    refine ⟨N₀, ?_⟩
    intro N hN heven
    obtain ⟨ht, hs⟩ := htailbound N hN
    exact (by simpa only [Real.rpow_one] using ht heven :
      |largeTail (actualSource s) (cutoff p.cutoffPow N) N -
        singularSeries N * plainMass (actualSource s) N| ≤ C * N / Real.log N).trans hs
  apply EventuallyEven.mono
    (htailEven.and (actual_centerCorrection_eventually_small s p.cutoffPow (ε / 2) hhalf))
  intro N ⟨ht, hc⟩
  unfold reflectionOrdinaryError
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ (ε / 2) * mainScale s N + (ε / 2) * mainScale s N := add_le_add ht hc
    _ = ε * mainScale s N := by ring

/-- The two uses of the same actual prime-pair sum give the paper's
comparison identity before either ordinary error is discarded. -/
theorem centeredBII_add_log_mul_actualCore (s : Shell) (p : FixedParameters) (N U V : ℕ)
    (hK : cutoff p.cutoffPow N ≤ N) (hlog : Real.log N ≠ 0) :
    centeredBII s N U V + Real.log N * actualCore s p N =
      reflectionOrdinaryError s p N -
        (shortBridge s N U V - singularSeries N * plainMass (actualSource s) N) := by
  have hcore := finite_ledger (actualSource s) (actualSource_unitSupport s)
    (cutoff p.cutoffPow) singularSeries N hK hlog
  have hvaughan := exact_eval_split s N U V
  unfold actualCore reflectionOrdinaryError
  linarith only [hcore, hvaughan]

/-- A two-sided estimate for the Vaughan short bridge is sufficient for
the two reflected quantities to agree on the main scale. The ordinary
error in the original reflected ledger is discharged unconditionally. -/
theorem eventually_centeredBII_compare_actualCore (s : Shell) (U V : ℕ → ℕ)
    (hshort : ∀ ε : ℝ, 0 < ε → EventuallyEven (fun N =>
      |shortBridge s N (U N) (V N) - singularSeries N * plainMass (actualSource s) N| ≤
        ε * mainScale s N)) :
    ∃ c₀ : ℕ, ∀ p : FixedParameters, c₀ ≤ p.cutoffPow →
      ∀ ε : ℝ, 0 < ε → EventuallyEven (fun N =>
        |centeredBII s N (U N) (V N) + Real.log N * actualCore s p N| ≤
          ε * mainScale s N) := by
  obtain ⟨c₀, hreflection⟩ := reflectionOrdinaryError_eventually_small s
  refine ⟨c₀, ?_⟩
  intro p hp ε hε
  have hhalf : 0 < ε / 2 := by positivity
  apply EventuallyEven.mono
    ((hreflection p hp (ε / 2) hhalf).and
      ((hshort (ε / 2) hhalf).and (eventuallyEven_cutoff_preconditions p.cutoffPow)))
  intro N ⟨hreflectionN, hshortN, _, hlog, _, hK⟩
  rw [centeredBII_add_log_mul_actualCore s p N (U N) (V N) hK hlog]
  calc
    _ ≤ _ := abs_sub _ _
    _ ≤ (ε / 2) * mainScale s N + (ε / 2) * mainScale s N :=
      add_le_add hreflectionN hshortN
    _ = ε * mainScale s N := by ring

/-- A budget for one of the two formulations gives the corresponding
budget for the other with any positive allowance. Both formulations
keep the same actual source, the same shell and the same even target. -/
theorem eventual_centeredBII_budget_iff_actualCore (s : Shell) (U V : ℕ → ℕ)
    (hshort : ∀ ε : ℝ, 0 < ε → EventuallyEven (fun N =>
      |shortBridge s N (U N) (V N) - singularSeries N * plainMass (actualSource s) N| ≤
        ε * mainScale s N)) :
    ∃ c₀ : ℕ, ∀ p : FixedParameters, c₀ ≤ p.cutoffPow → ∀ b : ℝ,
      (∀ ε : ℝ, 0 < ε → EventuallyEven (fun N =>
        -(b + ε) * mainScale s N ≤ centeredBII s N (U N) (V N))) ↔
      (∀ ε : ℝ, 0 < ε → EventuallyEven (fun N =>
        Real.log N * actualCore s p N ≤ (b + ε) * mainScale s N)) := by
  obtain ⟨c₀, hcompare⟩ := eventually_centeredBII_compare_actualCore s U V hshort
  refine ⟨c₀, ?_⟩
  intro p hp b
  constructor
  · intro hvaughan ε hε
    have hhalf : 0 < ε / 2 := by positivity
    apply EventuallyEven.mono ((hvaughan (ε / 2) hhalf).and (hcompare p hp (ε / 2) hhalf))
    intro N ⟨hbudget, herror⟩
    have hup := (abs_le.mp herror).2
    linarith only [hbudget, hup]
  · intro hcore ε hε
    have hhalf : 0 < ε / 2 := by positivity
    apply EventuallyEven.mono ((hcore (ε / 2) hhalf).and (hcompare p hp (ε / 2) hhalf))
    intro N ⟨hbudget, herror⟩
    have hlo := (abs_le.mp herror).1
    linarith only [hbudget, hlo]

def biiBudget : ℝ := 2031 / 10000

/-- A fixed loss in the short terms and a centered Type II cost can be
charged together against the certified actual source mass. -/
theorem eventual_prime_pairs_of_bii_of_short_loss (s : Shell) (U V : ℕ → ℕ)
    {b η shortLoss : ℝ} (hη : 0 < η)
    (hgap : b + η + shortLoss < YWindow.leanMassDensity)
    (hordinary : EventuallyEven fun N =>
      singularSeries N * plainMass (actualSource s) N -
          shortLoss * mainScale s N ≤ shortBridge s N (U N) (V N))
    (hBII : EventuallyEven fun N =>
      -b * mainScale s N ≤ centeredBII s N (U N) (V N)) :
    EventuallyEven fun N =>
      η * mainScale s N ≤ primePairMass s N ∧
        0 < primePairMass s N ∧ Represents N := by
  let sourceLoss := (YWindow.leanMassDensity - (b + η + shortLoss)) / 2
  have hsourceLoss : 0 < sourceLoss := by
    dsimp [sourceLoss]
    linarith
  have hm := YWindow.actual_mass_lower s hsourceLoss
  apply EventuallyEven.mono
    ((eventuallyEven_ge 2).and (hm.and (hordinary.and hBII)))
  intro N hN
  rcases hN with ⟨hN, hm, hord, hbii⟩
  have hp : 0 < mainScale s N := mainScale_pos s (by omega)
  have hm' : (YWindow.leanMassDensity - sourceLoss) * mainScale s N ≤
      singularSeries N * plainMass (actualSource s) N := by
    rw [mainScale]
    nlinarith only [mul_le_mul_of_nonneg_left hm (singularSeries_pos N).le]
  have hmargin : η ≤ YWindow.leanMassDensity - sourceLoss - shortLoss - b := by
    dsimp [sourceLoss]
    linarith
  have hmargin' := mul_le_mul_of_nonneg_right hmargin hp.le
  have hsplit := exact_eval_split s N (U N) (V N)
  have hminorant := actualSource_primePair_le s N
  have hbound : η * mainScale s N ≤ primePairMass s N := by
    linarith only [hsplit, hminorant, hmargin', hm', hord, hbii]
  have hpos : 0 < primePairMass s N := (mul_pos hη hp).trans_le hbound
  exact ⟨hbound, hpos, represents_of_positive_mass s N hpos⟩

/-- Arbitrarily small ordinary short-term error leaves the full strict gap
between the Type II cost and the certified source mass. -/
theorem eventual_prime_pairs_of_bii_with_margin (s : Shell) (U V : ℕ → ℕ)
    {b η : ℝ} (hη : 0 < η)
    (hgap : b + η < YWindow.leanMassDensity)
    (hordinary : ∀ ε : ℝ, 0 < ε → EventuallyEven fun N =>
      singularSeries N * plainMass (actualSource s) N -
          ε * mainScale s N ≤ shortBridge s N (U N) (V N))
    (hBII : EventuallyEven fun N =>
      -b * mainScale s N ≤ centeredBII s N (U N) (V N)) :
    EventuallyEven fun N =>
      η * mainScale s N ≤ primePairMass s N ∧
        0 < primePairMass s N ∧ Represents N := by
  let ε := (YWindow.leanMassDensity - (b + η)) / 2
  have hε : 0 < ε := by
    dsimp [ε]
    linarith
  have htotal : b + η + ε < YWindow.leanMassDensity := by
    dsimp [ε]
    linarith
  exact eventual_prime_pairs_of_bii_of_short_loss s U V hη htotal
    (hordinary ε hε) hBII

/-- The numerical Type II budget with the paper's fixed short-term allowance. -/
theorem eventual_prime_pairs_of_bii (s : Shell) (U V : ℕ → ℕ)
    (hordinary : EventuallyEven fun N =>
      singularSeries N * plainMass (actualSource s) N -
          (1 / 50000 : ℝ) * mainScale s N ≤ shortBridge s N (U N) (V N))
    (hBII : EventuallyEven fun N =>
      -biiBudget * mainScale s N ≤ centeredBII s N (U N) (V N)) :
    EventuallyEven fun N =>
      (1 / 30 : ℝ) * mainScale s N ≤ primePairMass s N ∧ Represents N := by
  have hη : (0 : ℝ) < 1 / 30 := by norm_num
  have hgap : biiBudget + (1 / 30 : ℝ) + 1 / 50000 < YWindow.leanMassDensity := by
    norm_num [biiBudget, YWindow.leanMassDensity]
  exact (eventual_prime_pairs_of_bii_of_short_loss s U V hη hgap
    hordinary hBII).mono (fun _ ⟨hbound, _, hrep⟩ => ⟨hbound, hrep⟩)

/-- Main conclusion at the paper's fixed Vaughan cutoff. The ordinary
inputs are the three term estimates and the signed input is the full
centered bilinear bound at each sufficiently large even target. -/
theorem eventual_prime_pairs_of_paper_bii (s : Shell) {b η : ℝ}
    (hη : 0 < η) (hgap : b + η < YWindow.leanMassDensity)
    (hordinary : PaperOrdinaryEstimates s)
    (hBII : EventuallyEven fun N =>
      -b * mainScale s N ≤ centeredBII s N (paperCutoff N) (paperCutoff N)) :
    EventuallyEven fun N =>
      η * mainScale s N ≤ primePairMass s N ∧ 0 < primePairMass s N ∧ Represents N := by
  apply eventual_prime_pairs_of_bii_with_margin s paperCutoff paperCutoff hη hgap ?_ hBII
  intro ε hε
  apply EventuallyEven.mono (paper_shortBridge_eventually_small s hordinary ε hε)
  intro N hN
  linarith only [(abs_le.mp hN).1]

end GoldbachChowla.ReflectedVaughan
