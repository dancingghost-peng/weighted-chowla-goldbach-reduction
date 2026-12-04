import GoldbachChowla.Analytic.SourceCertificateMassAssembly
import GoldbachChowla.Analytic.SourceActualTupleCellCover
import GoldbachChowla.Assembly.CertifiedMassLedger
import GoldbachChowla.Analytic.FullSourcePrefixEnvelope
import GoldbachChowla.Certificate.GridThree
import GoldbachChowla.Certificate.GridFour
import GoldbachChowla.Certificate.GridFive
import GoldbachChowla.Certificate.SmallGrid

/-! Certified global mass of the actual signed arithmetic source.

The proof uses the actual finite canonical composite carrier, fixed
selected arithmetic leaves, the literal integer checker row bounds,
ordinary theta PNT, and the one-sided unit deletion theorem. No BV,
reflected-core budget, or integral-density mean is assumed.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Topology

namespace GoldbachChowla

open Filter Finset Real Asymptotics
open Certificate

def sourceCertificateMesh (r : ℕ) : ℕ :=
  if r = 2 then 4096 else if r = 3 then 1024 else if r = 4 then 256 else 128

def sourceCertificateSelection (r : ℕ) : Finset (List ℕ) :=
  if r = 2 then selectedThreeAll else if r = 3 then selectedFourAll
  else if r = 4 then selectedFiveAll else if r = 5 then selectedSixAll
  else if r = 6 then selectedSevenAll else ∅

theorem sourceCertificateMesh_ge (r : ℕ) (hr : r ∈ Finset.Icc 2 6) :
    128 ≤ sourceCertificateMesh r := by
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hr
  interval_cases r <;> norm_num [sourceCertificateMesh]

theorem sourceCertificateMesh_divisible (r : ℕ) (hr : r ∈ Finset.Icc 2 6) :
    8 ∣ sourceCertificateMesh r := by
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hr
  interval_cases r <;> norm_num [sourceCertificateMesh]

theorem sourceCertificate_checkedTotal_sum :
    (∑ r ∈ Finset.Icc 2 6,
      checkedTotal (r+1) (sourceCertificateMesh r) (sourceCertificateSelection r)) ≤
      76349873745772 := by
  let B : ℕ → ℕ := fun r =>
    if r = 2 then 69104914996301 else if r = 3 then 6993977084805
    else if r = 4 then 235731065574 else if r = 5 then 13763939729 else 1486659363
  have hrow : ∀ r ∈ Finset.Icc 2 6,
      checkedTotal (r+1) (sourceCertificateMesh r) (sourceCertificateSelection r) ≤ B r := by
    intro r hr
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hr
    interval_cases r
    · have he := congrArg₂ (checkedTotal 3)
        (show sourceCertificateMesh 2 = 4096 from rfl)
        (show sourceCertificateSelection 2 = selectedThreeAll from rfl)
      exact (congrArg (fun n : ℕ => n ≤ 69104914996301) he).mpr
        gridThree_checkedTotal_le_witness
    · have he := congrArg₂ (checkedTotal 4)
        (show sourceCertificateMesh 3 = 1024 from rfl)
        (show sourceCertificateSelection 3 = selectedFourAll from rfl)
      exact (congrArg (fun n : ℕ => n ≤ 6993977084805) he).mpr
        gridFour_checkedTotal_upper
    · have he := congrArg₂ (checkedTotal 5)
        (show sourceCertificateMesh 4 = 256 from rfl)
        (show sourceCertificateSelection 4 = selectedFiveAll from rfl)
      exact (congrArg (fun n : ℕ => n ≤ 235731065574) he).mpr
        (Nat.le_of_eq gridFive_checkedTotal)
    · have he := congrArg₂ (checkedTotal 6)
        (show sourceCertificateMesh 5 = 128 from rfl)
        (show sourceCertificateSelection 5 = selectedSixAll from rfl)
      exact (congrArg (fun n : ℕ => n ≤ 13763939729) he).mpr
        (Nat.le_of_eq six_refined_total)
    · have he := congrArg₂ (checkedTotal 7)
        (show sourceCertificateMesh 6 = 128 from rfl)
        (show sourceCertificateSelection 6 = selectedSevenAll from rfl)
      exact (congrArg (fun n : ℕ => n ≤ 1486659363) he).mpr
        (Nat.le_of_eq seven_refined_total)
  have hsum := Finset.sum_le_sum hrow
  have hB : (∑ r ∈ Finset.Icc 2 6, B r) = 76349873745772 := by
    rw [Finset.sum_Icc_succ_top (show 2 ≤ 5+1 by omega),
      Finset.sum_Icc_succ_top (show 2 ≤ 4+1 by omega),
      Finset.sum_Icc_succ_top (show 2 ≤ 3+1 by omega),
      Finset.sum_Icc_succ_top (show 2 ≤ 2+1 by omega), Finset.Icc_self, Finset.sum_singleton]
    norm_num [B]
  exact hsum.trans_eq hB

theorem sourceCertificate_real_budget :
    (∑ r ∈ Finset.Icc 2 6,
      (checkedTotal (r+1) (sourceCertificateMesh r) (sourceCertificateSelection r) : ℝ)/scale) ≤
      76349873745772/(10^14 : ℝ) := by
  rw [← Finset.sum_div]
  have hh : (∑ r ∈ Finset.Icc 2 6,
      (checkedTotal (r+1) (sourceCertificateMesh r) (sourceCertificateSelection r) : ℝ)) ≤
      (76349873745772 : ℝ) := by
    exact_mod_cast sourceCertificate_checkedTotal_sum
  simpa only [scale, Nat.cast_pow, Nat.cast_ofNat] using
    div_le_div_of_nonneg_right hh (Nat.cast_nonneg scale)

/-- The actual integer composite loss is paid by the actual five selected
leaf families. Unique sorted factor reconstruction prevents a factorial
loss or a duplicated source term. -/
theorem unprojectedCompositeLoss_sum_le_certificateCells (s : Shell) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, Real.log n*unprojectedCompositeLoss s N n) ≤
      ∑ r ∈ Finset.Icc 2 6,
        ∑ a ∈ sourceCertificateLeaves (sourceCertificateMesh r) r (sourceCertificateSelection r),
          sourcePrimeCellMass s N a.mesh r a.index := by
  apply unprojectedCompositeLoss_sum_le_cell_cover s N
    (fun r => sourceCertificateLeaves (sourceCertificateMesh r) r (sourceCertificateSelection r))
  intro r hr v hv
  exact sourceCertificateLeaves_cover_actual s N (sourceCertificateMesh r)
    (sourceCertificateSelection r) (sourceCertificateMesh_ge r hr)
    (sourceCertificateMesh_divisible r hr) v hv

theorem unprojectedCompositeLoss_certificate_eventually_le (s : Shell)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ Finset.Icc 1 N, Real.log n*unprojectedCompositeLoss s N n) ≤
        (76349873745772/(10^14 : ℝ)+ε)*shellLength s N := by
  let η := ε/5
  have hη : 0 < η := by dsimp [η]; positivity
  have hall : ∀ᶠ N : ℕ in atTop, ∀ r ∈ Finset.Icc 2 6,
      (∑ a ∈ sourceCertificateLeaves (sourceCertificateMesh r) r (sourceCertificateSelection r),
        sourcePrimeCellMass s N a.mesh r a.index) ≤
      ((checkedTotal (r+1) (sourceCertificateMesh r) (sourceCertificateSelection r) : ℝ)/scale+η)*
        shellLength s N := by
    apply (Filter.eventually_all_finset (Finset.Icc 2 6)).mpr
    intro r hr
    exact sourceCertificateLeaves_mass_eventually_le s (sourceCertificateMesh r) r
      (sourceCertificateSelection r) hr hη
  filter_upwards [hall, eventually_ge_atTop (1 : ℕ)] with N hN hNpos
  have hlen : 0 ≤ shellLength s N := (shellLength_pos s (by omega)).le
  calc
    _ ≤ ∑ r ∈ Finset.Icc 2 6,
        ∑ a ∈ sourceCertificateLeaves (sourceCertificateMesh r) r (sourceCertificateSelection r),
          sourcePrimeCellMass s N a.mesh r a.index :=
      unprojectedCompositeLoss_sum_le_certificateCells s N
    _ ≤ ∑ r ∈ Finset.Icc 2 6,
        ((checkedTotal (r+1) (sourceCertificateMesh r) (sourceCertificateSelection r) : ℝ)/scale+η)*
          shellLength s N := Finset.sum_le_sum fun r hr => hN r hr
    _ = ((∑ r ∈ Finset.Icc 2 6,
        (checkedTotal (r+1) (sourceCertificateMesh r) (sourceCertificateSelection r) : ℝ)/scale)+
        5*η)*shellLength s N := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
      norm_num only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    _ ≤ (76349873745772/(10^14 : ℝ)+ε)*shellLength s N := by
      apply mul_le_mul_of_nonneg_right _ hlen
      have hηeq : (5 : ℝ)*η = ε := by dsimp [η]; ring
      rw [hηeq]
      exact add_le_add sourceCertificate_real_budget le_rfl

theorem sourceShell_prime_log_sum_eq_theta (s : Shell) (N : ℕ) (hN : 0 < N) :
    (∑ n ∈ Finset.Icc 1 N, if shellMem s N n ∧ n.Prime then Real.log n else 0) =
      primeThetaShellMass s N 1 := by
  have hr : 0 < s.right := s.left_pos.trans s.left_lt_right
  have hl0 : 0 ≤ s.left*(N : ℝ) := mul_nonneg s.left_pos.le (Nat.cast_nonneg N)
  have hu0 : 0 ≤ s.right*(N : ℝ) := mul_nonneg hr.le (Nat.cast_nonneg N)
  have hset : (Finset.Icc 1 N).filter (fun p => shellMem s N p ∧ p.Prime) =
      (Finset.Ioc ⌊s.left*N⌋₊ ⌊s.right*N⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc,
      Nat.floor_lt hl0, Nat.le_floor_iff hu0]
    constructor
    · rintro ⟨hpN, hJ, hp⟩
      exact ⟨hJ, hp⟩
    · rintro ⟨hJ, hp⟩
      exact ⟨⟨hp.one_le, (shellMem_lt_target s hN hJ).le⟩, hJ, hp⟩
  rw [← Finset.sum_filter, hset]
  simp only [primeThetaShellMass, Nat.cast_one, div_one]

theorem sourceShell_prime_log_mass_lower (s : Shell) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (1-ε)*shellLength s N ≤
        ∑ n ∈ Finset.Icc 1 N, if shellMem s N n ∧ n.Prime then Real.log n else 0 := by
  filter_upwards [primeThetaShellMass_uniform_relative s (1/16) (by norm_num) hε,
    eventually_ge_atTop (1 : ℕ)] with N htheta hN
  have hpwr : (1 : ℝ) ≤ (N : ℝ)^(1-(1/16 : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  have hh := htheta 1 (by omega) (by simpa only [Nat.cast_one] using hpwr)
  simp only [Nat.cast_one, div_one] at hh
  rw [sourceShell_prime_log_sum_eq_theta s N (by omega)]
  have hl := (neg_le_abs (primeThetaShellMass s N 1-shellLength s N)).trans hh
  nlinarith only [hl]

theorem source_prime_unit_deletion_eventually_small (s : Shell) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (Real.log N)^2/Real.log 2 ≤ ε*shellLength s N := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let δ := ε*(s.right-s.left)*Real.log 2
  have hδ : 0 < δ := mul_pos (mul_pos hε (sub_pos.mpr s.left_lt_right)) hlog2
  have hlo : (fun X : ℝ => (Real.log X)^(2 : ℝ)) =o[atTop] (fun X : ℝ => X^(1 : ℝ)) :=
    isLittleO_log_rpow_rpow_atTop 2 (by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (hlo.def hδ)] with N hN
  simp only [Real.rpow_two, Real.rpow_one] at hN
  rw [Real.norm_of_nonneg (sq_nonneg (Real.log (N : ℝ))),
    Real.norm_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))] at hN
  apply (div_le_iff₀ hlog2).mpr
  change (Real.log N)^2 ≤ ε*((s.right-s.left)*(N : ℝ))*Real.log 2
  dsimp [δ] at hN
  nlinarith only [hN]

theorem actual_plainMass_eq_Icc (s : Shell) (N : ℕ) :
    plainMass (actualSource s) N = ∑ n ∈ Finset.Icc 1 N, actualSource s N n := by
  unfold plainMass
  apply Finset.sum_subset
  · intro n hn
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hn).1, (Finset.mem_Ico.mp hn).2.le⟩
  · intro n hn hnot
    have hcc := Finset.mem_Icc.mp hn
    have hlt : ¬ n < N := fun h => hnot (Finset.mem_Ico.mpr ⟨hcc.1,h⟩)
    have heq : n = N := by omega
    subst n
    exact actualSource_target_eq_zero s N

/-- Unconditional certified lower mass of the actual arithmetic source.
This theorem retains its literal fixed source, shell, and N-unit
projection. It does not assert equality with actualDensity. -/
theorem actualCertifiedMassLower_unconditional (s : Shell) : ActualCertifiedMassLower s := by
  intro ε hε
  apply eventuallyEven_of_atTop
  let η := ε/4
  have hη : 0 < η := by dsimp [η]; positivity
  have hcert : certifiedDensity ≤ 1-76349873745772/(10^14 : ℝ) := by
    norm_num [certifiedDensity]
  filter_upwards [unprojectedCompositeLoss_certificate_eventually_le s hη,
    sourceShell_prime_log_mass_lower s hη, source_prime_unit_deletion_eventually_small s hη,
    eventually_ge_atTop (1 : ℕ)] with N hloss hprime hdelete hN
  have hlen : 0 ≤ shellLength s N := (shellLength_pos s (by omega)).le
  have hunit := actualSource_mass_lower_of_unprojected s N (by omega)
  rw [← actual_plainMass_eq_Icc s N, unprojectedSource_sum_eq_prime_sub_loss] at hunit
  have hcoeff : certifiedDensity-ε ≤ 1-76349873745772/(10^14 : ℝ)-3*η := by
    dsimp [η]
    linarith only [hcert, hε]
  have hscale := mul_le_mul_of_nonneg_right hcoeff hlen
  nlinarith only [hunit, hloss, hprime, hdelete, hscale]

end GoldbachChowla
