import GoldbachChowla.Source.SquareCorrectionMass
import GoldbachChowla.Analytic.ElementaryAsymptotics

/-! A quantitative power-saving cardinality bound for the actual square
correction on the actual interior shell. The natural cutoff is constructed,
not supplied as an eventual mathematical assumption. -/
set_option autoImplicit false
noncomputable section
open Filter Topology

namespace GoldbachChowla

def squareCorrectionCutoff (s : Shell) (N : ℕ) : ℕ :=
  ⌊(s.left*(N : ℝ))^(1/16 : ℝ)⌋₊

theorem squareCorrectionCutoff_power (s : Shell) (N : ℕ) :
    (squareCorrectionCutoff s N : ℝ)^16 ≤ s.left*N := by
  have hx : 0 ≤ s.left*(N : ℝ) := mul_nonneg s.left_pos.le (Nat.cast_nonneg N)
  have hroot : 0 ≤ (s.left*(N : ℝ))^(1/16 : ℝ) := Real.rpow_nonneg hx _
  have hf := Nat.floor_le hroot
  have hp : ((s.left*(N : ℝ))^(1/16 : ℝ))^(16 : ℕ) = s.left*N := by
    calc
      _ = ((s.left*(N : ℝ))^(1/16 : ℝ))^(16 : ℝ) := (Real.rpow_natCast _ _).symm
      _ = (s.left*(N : ℝ))^((1/16 : ℝ)*16) := (Real.rpow_mul hx _ _).symm
      _ = _ := by norm_num
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hf 16).trans_eq hp

theorem squareCorrection_root_tendsto (s : Shell) :
    Tendsto (fun N : ℕ => (s.left*(N : ℝ))^(1/16 : ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/16)).comp
    (tendsto_const_nhds.pos_mul_atTop s.left_pos tendsto_natCast_atTop_atTop)

theorem eventually_squareCorrectionCutoff_lower (s : Shell) :
    ∀ᶠ N : ℕ in atTop, 0 < squareCorrectionCutoff s N ∧
      (s.left*(N : ℝ))^(1/16 : ℝ)/2 ≤ squareCorrectionCutoff s N := by
  filter_upwards [(squareCorrection_root_tendsto s).eventually_ge_atTop 2]
    with N hN
  have hf := Nat.lt_floor_add_one ((s.left*(N : ℝ))^(1/16 : ℝ))
  have hl : (1 : ℝ) ≤ squareCorrectionCutoff s N := by
    change (1 : ℝ) ≤ (⌊(s.left*(N : ℝ))^(1/16 : ℝ)⌋₊ : ℝ)
    linarith
  constructor
  · exact_mod_cast hl
  · change _ ≤ (⌊(s.left*(N : ℝ))^(1/16 : ℝ)⌋₊ : ℝ)
    linarith

theorem eventually_squareCorrection_card_power (s : Shell) :
    ∀ᶠ N : ℕ in atTop, ((squareCorrectionSet s N).card : ℝ) ≤
      (4/s.left^(1/16 : ℝ))*(N : ℝ)^(15/16 : ℝ) := by
  filter_upwards [eventually_squareCorrectionCutoff_lower s,
    eventually_ge_atTop (1 : ℕ)] with N hK hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : 0 < s.left^(1/16 : ℝ) := Real.rpow_pos_of_pos s.left_pos _
  have hb : 0 < (N : ℝ)^(1/16 : ℝ) := Real.rpow_pos_of_pos hNr _
  have hKreal : (0 : ℝ) < squareCorrectionCutoff s N := by exact_mod_cast hK.1
  have hroot : (s.left*(N : ℝ))^(1/16 : ℝ) =
      s.left^(1/16 : ℝ)*(N : ℝ)^(1/16 : ℝ) :=
    Real.mul_rpow s.left_pos.le hNr.le
  have hlo := hK.2
  rw [hroot] at hlo
  have hjoin : (N : ℝ)^(15/16 : ℝ)*(N : ℝ)^(1/16 : ℝ) = N := by
    rw [← Real.rpow_add hNr]
    norm_num
  have hscale : (4/s.left^(1/16 : ℝ))*(N : ℝ)^(15/16 : ℝ)*
      (s.left^(1/16 : ℝ)*(N : ℝ)^(1/16 : ℝ)/2) = 2*N := by
    calc
      _ = 2*((N : ℝ)^(15/16 : ℝ)*(N : ℝ)^(1/16 : ℝ)) := by
        field_simp
        ring
      _ = _ := by rw [hjoin]
  have hmul := mul_le_mul_of_nonneg_left hlo
    (show 0 ≤ (4/s.left^(1/16 : ℝ))*(N : ℝ)^(15/16 : ℝ) by positivity)
  rw [hscale] at hmul
  exact (squareCorrectionSet_card_le s N (squareCorrectionCutoff s N) hK.1
    (squareCorrectionCutoff_power s N)).trans ((div_le_iff₀ hKreal).mpr hmul)

theorem eventually_squareCorrectionMass_power (s : Shell) :
    ∀ᶠ N : ℕ in atTop, squareCorrectionMass s N ≤
      ((16/5 : ℝ)*Real.sqrt (4/s.left^(1/16 : ℝ)))*
        (N : ℝ)^(31/32 : ℝ)*(1+Real.log N)^(5/2 : ℝ) := by
  filter_upwards [eventually_squareCorrection_card_power s,
    eventually_ge_atTop (1 : ℕ)] with N hc hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let H : ℝ := 1+Real.log N
  let C : ℝ := 4/s.left^(1/16 : ℝ)
  have hH : 0 < H := by dsimp [H]; linarith [Real.log_natCast_nonneg N]
  have hC : 0 < C := div_pos (by norm_num) (Real.rpow_pos_of_pos s.left_pos _)
  have hj : (N : ℝ)^(15/16 : ℝ)*(N : ℝ) = (N : ℝ)^(31/16 : ℝ) := by
    calc
      _ = (N : ℝ)^(15/16 : ℝ)*(N : ℝ)^(1 : ℝ) := by rw [Real.rpow_one]
      _ = (N : ℝ)^((15/16 : ℝ)+1) := (Real.rpow_add hNr _ _).symm
      _ = _ := by norm_num
  have hnroot : Real.sqrt ((N : ℝ)^(31/16 : ℝ)) = (N : ℝ)^(31/32 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNr.le]
    norm_num
  have hHroot : Real.sqrt (H^3) = H^(3/2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    have hnat : H^3 = H^(3 : ℝ) := (Real.rpow_natCast H 3).symm
    rw [hnat, ← Real.rpow_mul hH.le]
    norm_num
  have hroot : Real.sqrt ((C*(N : ℝ)^(15/16 : ℝ))*((N : ℝ)*H^3)) =
      Real.sqrt C*(N : ℝ)^(31/32 : ℝ)*H^(3/2 : ℝ) := by
    have harg : (C*(N : ℝ)^(15/16 : ℝ))*((N : ℝ)*H^3) =
        C*((N : ℝ)^(31/16 : ℝ)*H^3) := by rw [← hj]; ring
    rw [harg, Real.sqrt_mul hC.le, Real.sqrt_mul (Real.rpow_nonneg hNr.le _),
      hnroot, hHroot]
    ring
  have hHjoin : H*H^(3/2 : ℝ) = H^(5/2 : ℝ) := by
    calc
      _ = H^(1 : ℝ)*H^(3/2 : ℝ) := by rw [Real.rpow_one]
      _ = H^((1 : ℝ)+3/2) := (Real.rpow_add hH _ _).symm
      _ = _ := by norm_num
  have hlog : Real.log (N : ℝ) ≤ H := by dsimp [H]; linarith
  calc
    _ ≤ (16/5 : ℝ)*Real.log N*
        Real.sqrt ((C*(N : ℝ)^(15/16 : ℝ))*((N : ℝ)*H^3)) :=
      squareCorrectionMass_le_of_card s N _ hc
    _ = (16/5 : ℝ)*Real.log N*
        (Real.sqrt C*(N : ℝ)^(31/32 : ℝ)*H^(3/2 : ℝ)) := by rw [hroot]
    _ ≤ (16/5 : ℝ)*H*(Real.sqrt C*(N : ℝ)^(31/32 : ℝ)*H^(3/2 : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog (by norm_num)) (by positivity)
    _ = _ := by change _ = ((16/5 : ℝ)*Real.sqrt C)*(N : ℝ)^(31/32 : ℝ)*H^(5/2 : ℝ)
                rw [← hHjoin]
                ring

theorem squareCorrectionMass_power_log_bound (s : Shell) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, squareCorrectionMass s N ≤
      C*(N : ℝ)^(31/32 : ℝ)*(Real.log N)^(5/2 : ℝ) := by
  let C : ℝ := (16/5 : ℝ)*Real.sqrt (4/s.left^(1/16 : ℝ))
  have hC : 0 < C := mul_pos (by norm_num)
    (Real.sqrt_pos.mpr (div_pos (by norm_num) (Real.rpow_pos_of_pos s.left_pos _)))
  refine ⟨C*2^(5/2 : ℝ), mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_squareCorrectionMass_power s, hlog.eventually_ge_atTop 1]
    with N hmass hL
  have hL0 : 0 ≤ Real.log (N : ℝ) := by linarith
  have hH0 : 0 ≤ 1+Real.log (N : ℝ) := by linarith
  have hHp : (1+Real.log (N : ℝ))^(5/2 : ℝ) ≤
      2^(5/2 : ℝ)*(Real.log N)^(5/2 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hL0]
    exact Real.rpow_le_rpow hH0 (by linarith) (by norm_num)
  calc
    _ ≤ C*(N : ℝ)^(31/32 : ℝ)*(1+Real.log N)^(5/2 : ℝ) := hmass
    _ ≤ C*(N : ℝ)^(31/32 : ℝ)*(2^(5/2 : ℝ)*(Real.log N)^(5/2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hHp (by positivity)
    _ = _ := by ring

theorem eventually_squareCorrectionMass_log_precision (s : Shell) (P : ℝ) :
    ∀ᶠ N : ℕ in atTop, squareCorrectionMass s N ≤
      (N : ℝ)/(Real.log N)^P := by
  obtain ⟨C,hC,hbound⟩ := squareCorrectionMass_power_log_bound s
  have hsmall := (isLittleO_log_rpow_rpow_atTop (P+5/2)
    (by norm_num : (0 : ℝ) < 1/32)).tendsto_div_nhds_zero
  have hdecay : Tendsto (fun N : ℕ => C*((Real.log N)^(P+5/2)/(N : ℝ)^(1/32 : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := C)).mul (hsmall.comp tendsto_natCast_atTop_atTop)
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hbound, hdecay.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    hlog.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℕ)] with N hm hs hL hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hLp : 0 < Real.log (N : ℝ) := by linarith
  have hsmall' : C*(Real.log N)^(P+5/2) ≤ (N : ℝ)^(1/32 : ℝ) := by
    have hd : (C*(Real.log N)^(P+5/2))/(N : ℝ)^(1/32 : ℝ) ≤ 1 := by
      simpa only [mul_div_assoc] using hs
    have ht := (div_le_iff₀ (Real.rpow_pos_of_pos hNr (1/32 : ℝ))).mp hd
    simpa only [one_mul] using ht
  have hjoin : (N : ℝ)^(1/32 : ℝ)*(N : ℝ)^(31/32 : ℝ) = N := by
    rw [← Real.rpow_add hNr]
    norm_num
  apply hm.trans
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hLp P)).mpr
  calc
    _ = (C*(Real.log N)^(P+5/2))*(N : ℝ)^(31/32 : ℝ) := by
      rw [Real.rpow_add hLp]
      ring
    _ ≤ (N : ℝ)^(1/32 : ℝ)*(N : ℝ)^(31/32 : ℝ) :=
      mul_le_mul_of_nonneg_right hsmall' (Real.rpow_nonneg hNr.le _)
    _ = _ := hjoin

end GoldbachChowla
