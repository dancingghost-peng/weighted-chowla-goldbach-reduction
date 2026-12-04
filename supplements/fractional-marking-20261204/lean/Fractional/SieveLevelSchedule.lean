import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! The actual floor schedule sqrt(H)/(log N)^8, its logarithm, and
the finite Selberg error budget. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace GoldbachChowla.PublicSupplement.Fractional

def sieveLevelOf (H L : ℝ) : ℕ := ⌊Real.sqrt H/L^8⌋₊
def affineSieveLevel (N : ℕ) (H : ℝ) : ℕ := sieveLevelOf H (Real.log N)

theorem sieveLevel_floor_bounds (H L : ℝ) (hH : 0 < H) (hL : 0 < L)
    (hx : 2 ≤ Real.sqrt H/L^8) :
    1 ≤ sieveLevelOf H L ∧
    (sieveLevelOf H L : ℝ) ≤ Real.sqrt H/L^8 ∧
    Real.log H/2-8*Real.log L-Real.log 2 ≤ Real.log (sieveLevelOf H L) ∧
    Real.log (sieveLevelOf H L) ≤ Real.log H/2-8*Real.log L := by
  let X : ℝ := Real.sqrt H/L^8
  have hXpos : 0 < X := div_pos (Real.sqrt_pos.mpr hH) (pow_pos hL 8)
  have hfloor := Nat.floor_le hXpos.le
  have hfloor' := Nat.lt_floor_add_one X
  have hlower : X/2 ≤ (sieveLevelOf H L : ℝ) := by
    change X/2 ≤ (⌊X⌋₊ : ℝ)
    linarith
  have hRpos : (0 : ℝ) < sieveLevelOf H L := by linarith
  have hRone : 1 ≤ sieveLevelOf H L := by exact_mod_cast (show (0 : ℝ) < sieveLevelOf H L from hRpos)
  have hlogX : Real.log X = Real.log H/2-8*Real.log L := by
    dsimp [X]
    rw [Real.log_div (Real.sqrt_pos.mpr hH).ne' (pow_pos hL 8).ne',
      Real.log_sqrt hH.le, Real.log_pow]
    norm_num
  have hloglow := Real.log_le_log (div_pos hXpos (by norm_num)) hlower
  have hlogup := Real.log_le_log hRpos hfloor
  rw [Real.log_div hXpos.ne' (by norm_num), hlogX] at hloglow
  rw [hlogX] at hlogup
  exact ⟨hRone, hfloor, hloglow, hlogup⟩

theorem sieveLevel_error_budget (H L : ℝ) (hH : 0 ≤ H) (hL : 1 ≤ L)
    (hR : 1 ≤ sieveLevelOf H L) (hlogR : Real.log (sieveLevelOf H L) ≤ L) :
    (sieveLevelOf H L : ℝ)^2*(1+Real.log (sieveLevelOf H L))^10 ≤
      1024*H/L^6 := by
  have hLp : 0 < L := by linarith
  have hLne : L ≠ 0 := hLp.ne'
  have hRnonneg : (0 : ℝ) ≤ sieveLevelOf H L := Nat.cast_nonneg _
  have hfloor : (sieveLevelOf H L : ℝ) ≤ Real.sqrt H/L^8 :=
    Nat.floor_le (div_nonneg (Real.sqrt_nonneg H) (pow_nonneg hLp.le 8))
  have hm : (sieveLevelOf H L : ℝ)*L^8 ≤ Real.sqrt H :=
    (le_div_iff₀ (pow_pos hLp 8)).mp hfloor
  have hsq : ((sieveLevelOf H L : ℝ)*L^8)^2 ≤ H := by
    have hh := mul_self_le_mul_self (mul_nonneg hRnonneg (pow_nonneg hLp.le 8)) hm
    nlinarith only [hh, Real.sq_sqrt hH]
  have hR2 : (sieveLevelOf H L : ℝ)^2 ≤ H/L^16 := by
    apply (le_div_iff₀ (pow_pos hLp 16)).mpr
    nlinarith only [hsq]
  have hlogpos : 0 ≤ Real.log (sieveLevelOf H L) :=
    Real.log_nonneg (by exact_mod_cast hR)
  have hp : (1+Real.log (sieveLevelOf H L))^10 ≤ (2*L)^10 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 10
  calc
    _ ≤ (H/L^16)*(2*L)^10 := mul_le_mul hR2 hp
      (pow_nonneg (by linarith) 10) (div_nonneg hH (pow_nonneg hLp.le 16))
    _ = _ := by field_simp; ring

theorem loglog_div_log_tendsto :
    Tendsto (fun N : ℕ => Real.log (Real.log N)/Real.log N) atTop (𝓝 0) := by
  exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem sieveLevel_log_upper (H L : ℝ) (hH : 0 < H) (hL : 1 ≤ L)
    (hR : 1 ≤ sieveLevelOf H L) :
    Real.log (sieveLevelOf H L) ≤ Real.log H/2 := by
  have hLp : 0 < L := by linarith
  have hRpos : (0 : ℝ) < sieveLevelOf H L := by exact_mod_cast hR
  have hfloor : (sieveLevelOf H L : ℝ) ≤ Real.sqrt H/L^8 :=
    Nat.floor_le (div_nonneg (Real.sqrt_nonneg H) (pow_nonneg hLp.le 8))
  have hh := Real.log_le_log hRpos hfloor
  rw [Real.log_div (Real.sqrt_pos.mpr hH).ne' (pow_pos hLp 8).ne',
    Real.log_sqrt hH.le, Real.log_pow] at hh
  have hlog := Real.log_nonneg hL
  norm_num at hh
  linarith

theorem sieveLevel_uniform_log_schedule {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ H : ℝ, 0 < H → γ*Real.log N ≤ Real.log H →
      1 ≤ affineSieveLevel N H ∧
      (γ/4)*Real.log N ≤ Real.log (affineSieveLevel N H) ∧
      |Real.log (affineSieveLevel N H)-Real.log H/2| ≤ ε*Real.log N := by
  have hnlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hnll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hnlog
  have hlim : Tendsto (fun N : ℕ => 9*(Real.log (Real.log N)/Real.log N))
      atTop (𝓝 0) := by simpa using loglog_div_log_tendsto.const_mul 9
  have hsmall := hlim.eventually
    (gt_mem_nhds (show (0 : ℝ) < min (γ/4) ε by positivity))
  filter_upwards [hnlog.eventually_ge_atTop 1, hnll.eventually_ge_atTop 1, hsmall]
    with N hL hll hsmallN
  intro H hH hHlow
  have hLp : 0 < Real.log N := by linarith
  have hsmall' : 9*Real.log (Real.log N) ≤ min (γ/4) ε * Real.log N := by
    apply (div_le_iff₀ hLp).mp
    simpa only [mul_div_assoc] using hsmallN.le
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have herr : 8*Real.log (Real.log N)+Real.log 2 ≤ min (γ/4) ε*Real.log N := by
    linarith
  have hXpos : 0 < Real.sqrt H/(Real.log N)^8 :=
    div_pos (Real.sqrt_pos.mpr hH) (pow_pos hLp 8)
  have hlogX : Real.log (Real.sqrt H/(Real.log N)^8) =
      Real.log H/2-8*Real.log (Real.log N) := by
    rw [Real.log_div (Real.sqrt_pos.mpr hH).ne' (pow_pos hLp 8).ne',
      Real.log_sqrt hH.le, Real.log_pow]
    norm_num
  have hx : 2 ≤ Real.sqrt H/(Real.log N)^8 := by
    apply (Real.log_le_log_iff (by norm_num) hXpos).mp
    rw [hlogX]
    have hm := min_le_left (γ/4) ε
    nlinarith
  obtain ⟨hR, hup, hlowlog, huplog⟩ := sieveLevel_floor_bounds H (Real.log N) hH hLp hx
  change 1 ≤ sieveLevelOf H (Real.log N) ∧ _
  refine ⟨hR, ?_, ?_⟩
  · change γ/4*Real.log N ≤ Real.log (sieveLevelOf H (Real.log N))
    have hm := min_le_left (γ/4) ε
    nlinarith
  · change |Real.log (sieveLevelOf H (Real.log N))-Real.log H/2| ≤ ε*Real.log N
    rw [abs_le]
    have hm := min_le_right (γ/4) ε
    constructor <;> nlinarith

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.sieveLevel_uniform_log_schedule
#print axioms GoldbachChowla.PublicSupplement.Fractional.sieveLevel_error_budget
