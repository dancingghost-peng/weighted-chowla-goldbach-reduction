import ErdosStraus.BombieriVinogradov.PNT.MediumPNT
import GoldbachChowla.Basic.Shell
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.Lemmas

/-! Ordinary theta PNT and its uniform long-axis shell specialization.

The actual unconditional `MediumPNT` supplies psi.  Mathlib's proved
`psi-theta = O(sqrt)` transfers it to theta.  The final estimate is at the
actual remaining-prime scale `N/M`; it is uniform once that scale has a
fixed positive power lower bound. No short-interval PNT is needed.
-/
set_option autoImplicit false
noncomputable section
open Filter Asymptotics
open scoped BigOperators Classical Topology

namespace GoldbachChowla

theorem primeTheta_sub_id_isLittleO :
    (Chebyshev.theta - id) =o[atTop] (id : ℝ → ℝ) := by
  obtain ⟨c, hc, hpnt⟩ := MediumPNT
  have hscale : Tendsto (fun x : ℝ => (Real.log x)^((1 : ℝ)/10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/10)).comp Real.tendsto_log_atTop
  have hexp : Tendsto (fun x : ℝ => Real.exp (-c*(Real.log x)^((1 : ℝ)/10)))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hc)).mpr hscale)
  have hdecay : (fun x : ℝ => x*Real.exp (-c*(Real.log x)^((1 : ℝ)/10))) =o[atTop]
      (id : ℝ → ℝ) := by
    apply (isLittleO_iff_tendsto' ?_).mpr
    · apply hexp.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      dsimp
      field_simp [hx.ne']
    · filter_upwards [] with x
      intro hx
      change x = 0 at hx
      rw [hx, zero_mul]
  have hpsi := hpnt.trans_isLittleO hdecay
  have hsqrt : Real.sqrt =o[atTop] (id : ℝ → ℝ) := by
    apply (isLittleO_iff_tendsto' ?_).mpr
    · have hi : Tendsto (fun x : ℝ => (Real.sqrt x)⁻¹) atTop (𝓝 0) := by
        convert Real.tendsto_sqrt_atTop.inv_tendsto_atTop using 1
      simpa only [id_eq, Real.sqrt_div_self] using hi
    · filter_upwards [] with x
      intro hx
      change x = 0 at hx
      rw [hx, Real.sqrt_zero]
  have hgap := Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO hsqrt
  have heq : (Chebyshev.theta - id) =
      (Chebyshev.psi - id) - (Chebyshev.psi - Chebyshev.theta) := by
    ext x
    simp only [Pi.sub_apply]
    ring
  rw [heq]
  exact hpsi.sub hgap

theorem primeTheta_ratio_tendsto :
    Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1) := by
  have hz := primeTheta_sub_id_isLittleO.tendsto_div_nhds_zero
  have hh : Tendsto (fun x : ℝ => (Chebyshev.theta x-x)/x+1) atTop (𝓝 1) := by
    simpa only [Pi.sub_apply, id_eq, zero_add] using hz.add_const 1
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  field_simp [hx.ne'] <;> ring

theorem primeTheta_eventually_abs_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x-x| ≤ ε*x := by
  filter_upwards [primeTheta_sub_id_isLittleO.def hε, eventually_ge_atTop (0 : ℝ)]
    with x hx hx0
  simpa only [Pi.sub_apply, id_eq, Real.norm_eq_abs, abs_of_nonneg hx0] using hx

theorem primeTheta_shell_relative (s : Shell) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
      |Chebyshev.theta (s.right*T) - Chebyshev.theta (s.left*T) -
        (s.right-s.left)*T| ≤ ε*((s.right-s.left)*T) := by
  have hr : 0 < s.right := s.left_pos.trans s.left_lt_right
  have hsum : 0 < s.right+s.left := add_pos hr s.left_pos
  let δ : ℝ := ε*(s.right-s.left)/(s.right+s.left)
  have hδ : 0 < δ := div_pos (mul_pos hε (sub_pos.mpr s.left_lt_right)) hsum
  have hl : Tendsto (fun T : ℝ => s.left*T) atTop atTop :=
    Tendsto.const_mul_atTop s.left_pos tendsto_id
  have hu : Tendsto (fun T : ℝ => s.right*T) atTop atTop :=
    Tendsto.const_mul_atTop hr tendsto_id
  filter_upwards [hl.eventually (primeTheta_eventually_abs_sub_le hδ),
    hu.eventually (primeTheta_eventually_abs_sub_le hδ)] with T hL hU
  have heq : Chebyshev.theta (s.right*T)-Chebyshev.theta (s.left*T)-(s.right-s.left)*T =
      (Chebyshev.theta (s.right*T)-s.right*T)-(Chebyshev.theta (s.left*T)-s.left*T) := by ring
  rw [heq]
  calc
    _ ≤ |Chebyshev.theta (s.right*T)-s.right*T| +
        |Chebyshev.theta (s.left*T)-s.left*T| := abs_sub _ _
    _ ≤ δ*(s.right*T)+δ*(s.left*T) := add_le_add hU hL
    _ = ε*((s.right-s.left)*T) := by dsimp [δ]; field_simp [hsum.ne']

theorem primeTheta_power_shell_uniform_relative (s : Shell) (σ : ℝ) (hσ : 0 < σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, 0 < M → (M : ℝ) ≤ (N : ℝ)^(1-σ) →
      |Chebyshev.theta (s.right*N/M)-Chebyshev.theta (s.left*N/M)-shellLength s N/M| ≤
        ε*(shellLength s N/M) := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (primeTheta_shell_relative s hε)
  have hpower : Tendsto (fun N : ℕ => (N : ℝ)^σ) atTop atTop :=
    (tendsto_rpow_atTop hσ).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpower.eventually_ge_atTop T₀, eventually_ge_atTop (1 : ℕ)]
    with N hlarge hN
  intro M hM hMN
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hscale : (N : ℝ)^σ ≤ (N : ℝ)/M := by
    apply (le_div_iff₀ hMp).mpr
    calc
      (N : ℝ)^σ*M ≤ (N : ℝ)^σ*(N : ℝ)^(1-σ) :=
        mul_le_mul_of_nonneg_left hMN (Real.rpow_nonneg hNp.le σ)
      _ = (N : ℝ) := by rw [← Real.rpow_add hNp]; simp
  have hrel := hT₀ ((N : ℝ)/M) (hlarge.trans hscale)
  simpa only [shellLength, mul_div_assoc] using hrel

theorem primeTheta_Ioc_eq_sub {x y : ℝ} (hxy : x ≤ y) :
    (∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p) =
      Chebyshev.theta y-Chebyshev.theta x := by
  have h := Finset.sum_Ioc_consecutive
    (fun p : ℕ => if p.Prime then Real.log p else 0)
    (Nat.zero_le ⌊x⌋₊) (Nat.floor_mono hxy)
  simp only [Chebyshev.theta, Finset.sum_filter]
  linarith

def primeThetaShellMass (s : Shell) (N M : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioc ⌊s.left*N/M⌋₊ ⌊s.right*N/M⌋₊).filter Nat.Prime, Real.log p

theorem primeThetaShellMass_eq_theta (s : Shell) (N M : ℕ) :
    primeThetaShellMass s N M =
      Chebyshev.theta (s.right*N/M)-Chebyshev.theta (s.left*N/M) := by
  unfold primeThetaShellMass
  apply primeTheta_Ioc_eq_sub
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right s.left_lt_right.le (Nat.cast_nonneg N)) (Nat.cast_nonneg M)

theorem primeThetaShellMass_uniform_relative (s : Shell) (σ : ℝ) (hσ : 0 < σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, 0 < M → (M : ℝ) ≤ (N : ℝ)^(1-σ) →
      |primeThetaShellMass s N M-shellLength s N/M| ≤ ε*(shellLength s N/M) := by
  simpa only [primeThetaShellMass_eq_theta] using
    primeTheta_power_shell_uniform_relative s σ hσ hε

end GoldbachChowla
