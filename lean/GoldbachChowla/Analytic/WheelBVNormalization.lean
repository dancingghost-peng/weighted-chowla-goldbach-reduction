import GoldbachChowla.Analytic.ClassicalPrimeDistribution
import GoldbachChowla.Analytic.WheelNormalization

/-! Draft: quantitative prime mass for the actual wheel and the one-sided
normalization needed by the actual Goldbach reduction. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open Filter

namespace GoldbachChowla

theorem shellLength_le_target (s : Shell) (N : ℕ) : shellLength s N ≤ N := by
  apply mul_le_of_le_one_left (Nat.cast_nonneg N)
  linarith [s.left_pos, s.right_lt_one]

theorem eventually_wheelBudget_primeShellProfile_error (s : Shell) (a A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      |wheelBudget s a N-wheelLocalFactor a N*primeShellProfile s N| ≤
        C*(N : ℝ)/(Real.log N)^(A+1) := by
  let D := A+3*a+2
  obtain ⟨C,hC,hbv⟩ := eventually_wheelProgressionErrorSum_classical_BV s a D
    ((A+a+1 : ℕ) : ℝ) (by positivity)
  refine ⟨2*C+2, by positivity, ?_⟩
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := Real.tendsto_log_atTop.comp hL
  filter_upwards [hbv, eventually_primeShellProfile_normalization s 1 (by norm_num) le_rfl,
    eventually_wheelBudget_error s a, hL.eventually_ge_atTop 2,
    ht.eventually_ge_atTop 2] with N hbvN hprof hbudget hLN htN
  change 2 ≤ Real.log (Real.log (N : ℝ)) at htN
  let L := Real.log (N : ℝ)
  let I := primeShellProfile s N
  let r := wheelBonferroniOrder D N
  have hLp : 0 < L := by dsimp [L]; linarith
  have hLone : 1 ≤ L := by dsimp [L]; linarith
  have hI0 : 0 ≤ I := hprof.1
  have hI : I ≤ 2*(N : ℝ)/L := by
    apply (le_div_iff₀ hLp).mpr
    have hlen := shellLength_le_target s N
    dsimp [I,L]
    nlinarith [hprof.2]
  have hpow : 1 ≤ L^a := one_le_pow₀ hLone
  have hM : wheelMultiplier a N ≤ 2*L^a := by
    have hm := wheelMultiplier_le_log_power a N
    dsimp [L] at hpow ⊢
    linarith
  have hcombined (j : ℕ) (hjlo : r ≤ j) (hjhi : j ≤ r+1) :
      wheelMultiplier a N*wheelProgressionErrorSum s a N j I +
        |wheelDensityTruncation a N j-wheelLocalFactor a N| * I ≤
          (2*C+2)*(N : ℝ)/L^(A+1) := by
    have hb : wheelProgressionErrorSum s a N j I ≤ C*(N : ℝ)/L^(A+a+1) := by
      simpa only [Real.rpow_natCast] using hbvN j hjhi
    have hd := wheelDensityTruncation_error_le_log_power_of_order a A N j hLN htN hjlo
    calc
      _ ≤ (2*L^a)*(C*(N : ℝ)/L^(A+a+1))+(1/L^A)*(2*(N : ℝ)/L) := by
        exact add_le_add
          (mul_le_mul hM hb (wheelProgressionErrorSum_nonneg s a N j I) (by positivity))
          (mul_le_mul hd hI hI0 (by positivity))
      _ = _ := by
        simp only [pow_add, pow_succ]
        field_simp [hLp.ne'] <;> ring
  exact hbudget r I ((2*C+2)*(N : ℝ)/L^(A+1)) (wheelBonferroniOrder_even D N) hI0
    (hcombined r le_rfl (by omega)) (hcombined (r+1) (by omega) le_rfl)

def mainScaleLinearConstant (s : Shell) : ℝ :=
  2*primeEulerProduct*(s.right-s.left)

theorem mainScaleLinearConstant_pos (s : Shell) : 0 < mainScaleLinearConstant s :=
  mul_pos (mul_pos (by norm_num) primeEulerProduct_pos) (sub_pos.mpr s.left_lt_right)

theorem mainScale_ge_linear (s : Shell) (N : ℕ) :
    mainScaleLinearConstant s*(N : ℝ) ≤ mainScale s N := by
  have hlen0 : 0 ≤ shellLength s N :=
    mul_nonneg (sub_pos.mpr s.left_lt_right).le (Nat.cast_nonneg N)
  calc
    _ = (2*primeEulerProduct)*shellLength s N := by
      unfold mainScaleLinearConstant shellLength
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (singularSeries_ge_base N) hlen0

/-- The actual wheel budget has one-sided normalization at each fixed precision. -/
theorem eventuallyEven_wheelBudget_normalization_upper_at (s : Shell) (a : ℕ) (ha : 0 < a)
    (ε : ℝ) (hε : 0 < ε) :
    EventuallyEven (fun N => Real.log N*wheelBudget s a N ≤
      (1+ε)*mainScale s N) := by
  obtain ⟨C,hC,herr⟩ := eventually_wheelBudget_primeShellProfile_error s a 1
  let c := mainScaleLinearConstant s
  have hc : 0 < c := mainScaleLinearConstant_pos s
  let η : ℝ := min (ε/4) 1
  have hη : 0 < η := lt_min (by positivity) zero_lt_one
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηε : η ≤ ε/4 := min_le_left _ _
  have hnormalization : (1+η)^2+η ≤ 1+ε := by
    have hsq := mul_le_mul_of_nonneg_left hη1 hη.le
    nlinarith only [hsq, hηε]
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hgood : ∀ᶠ N : ℕ in atTop,
      |wheelBudget s a N-wheelLocalFactor a N*primeShellProfile s N| ≤
        C*(N : ℝ)/(Real.log N)^2 ∧
      Real.log N*primeShellProfile s N ≤ (1+η)*shellLength s N ∧
      1 ≤ Real.log (N : ℝ) ∧ C/(η*c) ≤ Real.log (N : ℝ) := by
    filter_upwards [herr, eventually_primeShellProfile_normalization s η hη hη1,
      hL.eventually_ge_atTop 1, hL.eventually_ge_atTop (C/(η*c))] with N he hp hl hs
    exact ⟨he,hp.2,hl,hs⟩
  apply EventuallyEven.mono
    (EventuallyEven.and (eventuallyEven_wheelLocalFactor_le_singularSeries a ha η hη)
      (eventuallyEven_of_atTop hgood))
  intro N hN
  obtain ⟨hlocal,herrN,hprof,hLone,hlarge⟩ := hN
  let L := Real.log (N : ℝ)
  let I := primeShellProfile s N
  let P := mainScale s N
  have hLp : 0 < L := by dsimp [L]; linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hP0 : 0 ≤ P := (mul_nonneg hc.le hN0).trans (mainScale_ge_linear s N)
  have hLerr : L*|wheelBudget s a N-wheelLocalFactor a N*I| ≤ η*P := by
    change C/(η*c) ≤ L at hlarge
    have hlarge' := (div_le_iff₀ (mul_pos hη hc)).mp hlarge
    have hlinear := mul_le_mul_of_nonneg_right hlarge' hN0
    calc
      _ ≤ L*(C*(N : ℝ)/L^2) := mul_le_mul_of_nonneg_left herrN hLp.le
      _ = C*(N : ℝ)/L := by field_simp [hLp.ne'] <;> ring
      _ ≤ η*(c*(N : ℝ)) := by
        apply (div_le_iff₀ hLp).mpr
        nlinarith only [hlinear]
      _ ≤ η*P := mul_le_mul_of_nonneg_left (mainScale_ge_linear s N) hη.le
  have hlen0 : 0 ≤ shellLength s N :=
    mul_nonneg (sub_pos.mpr s.left_lt_right).le hN0
  calc
    _ ≤ L*(wheelLocalFactor a N*I+
        |wheelBudget s a N-wheelLocalFactor a N*I|) := by
      apply mul_le_mul_of_nonneg_left _ hLp.le
      linarith [le_abs_self (wheelBudget s a N-wheelLocalFactor a N*I)]
    _ = wheelLocalFactor a N*(L*I)+
        L*|wheelBudget s a N-wheelLocalFactor a N*I| := by ring
    _ ≤ wheelLocalFactor a N*((1+η)*shellLength s N)+η*P :=
      add_le_add (mul_le_mul_of_nonneg_left hprof (wheelLocalFactor_nonneg a N)) hLerr
    _ ≤ ((1+η)*singularSeries N)*((1+η)*shellLength s N)+η*P :=
      add_le_add (mul_le_mul_of_nonneg_right hlocal
        (mul_nonneg (by linarith only [hη]) hlen0)) le_rfl
    _ = ((1+η)^2+η)*P := by
      dsimp [P,mainScale]
      ring
    _ ≤ (1+ε)*P := mul_le_mul_of_nonneg_right hnormalization hP0

/-- The fixed numerical tolerance used by the original two budget terminals. -/
theorem eventuallyEven_wheelBudget_normalization_upper (s : Shell) (a : ℕ) (ha : 0 < a) :
    EventuallyEven (fun N => Real.log N*wheelBudget s a N ≤
      (1+1/10000)*mainScale s N) :=
  eventuallyEven_wheelBudget_normalization_upper_at s a ha (1/10000) (by norm_num)

end GoldbachChowla
