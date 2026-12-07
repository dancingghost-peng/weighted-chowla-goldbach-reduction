import GoldbachChowla.Reflection.YWindowFinite
import GoldbachChowla.Analytic.SourceCertifiedGlobalMass
import GoldbachChowla.Assembly.CertifiedMassLedger

/-! Pointwise and eventual budget assembly for the local Y-window work.
The arithmetic estimates on the compensated detector and the open reflected
remainder enter the corresponding terminal statements as separate premises. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Filter

namespace GoldbachChowla.YWindow

def nativeScale (shell : Shell) (N : ℕ) : ℝ := mainScale shell N / Real.log N

def sourceCoordinates (m : ℕ) (i : Fin 4) : ℝ :=
  Real.log (m.primeFactorsList.getD i.val 1 : ℕ) / Real.log m

/-- Literal squarefree five-prime partners from the paper. Their fifth
coordinate is determined by the product of their five ordered factors. -/
def isPartner (m : ℕ) : Prop :=
  Squarefree m ∧ m.primeFactorsList.length = 5 ∧ InWindow (sourceCoordinates m)

def weight (shell : Shell) (N m : ℕ) : ℝ := by
  classical
  exact if shellMem shell N (N-m) ∧ m.Coprime N ∧ isPartner m
    then (Real.log m / Real.log N) * kernel (sourceCoordinates m) else 0

theorem weight_nonneg (shell : Shell) (N m : ℕ) : 0 ≤ weight shell N m := by
  classical
  unfold weight
  split
  · rename_i h
    exact mul_nonneg (div_nonneg (Real.log_natCast_nonneg m) (Real.log_natCast_nonneg N))
      ((by norm_num : (0 : ℝ) ≤ 1454048 / 1000000).trans (kernel_lower h.2.2.2.2))
  · exact le_rfl

def primeSource (shell : Shell) (N n : ℕ) : ℝ := by
  classical
  exact if shellMem shell N n ∧ n.Coprime N then primeWeight n else 0

def lossSource (shell : Shell) (N n : ℕ) : ℝ :=
  primeSource shell N n - actualSource shell N n

def reflected (shell : Shell) (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Ico 1 N, weight shell N (N-n) * f n

def charge (shell : Shell) (N : ℕ) : ℝ := -reflected shell N (actualSource shell N)

def ordinaryLossRatio (shell : Shell) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.Ico 1 N, lossSource shell N n) / shellLength shell N

def centeredLoss (shell : Shell) (N : ℕ) (I : ℝ) : ℝ :=
  reflected shell N (lossSource shell N) - ordinaryLossRatio shell N * I * nativeScale shell N

def detectionError (shell : Shell) (N : ℕ) (H : ℕ → ℝ) : ℝ :=
  reflected shell N H - reflected shell N (primeSource shell N)

/-- On any detector that agrees with the projected prime source on primes,
the finite error is a sum over the nonprime indices. -/
theorem detectionError_eq_composite (shell : Shell) (N : ℕ) (H : ℕ → ℝ)
    (hprime : ∀ n, n.Prime → H n = primeSource shell N n) :
    detectionError shell N H =
      ∑ n ∈ (Finset.Ico 1 N).filter (fun n => ¬n.Prime),
        weight shell N (N-n) * (H n - primeSource shell N n) := by
  classical
  unfold detectionError reflected
  rw [← Finset.sum_sub_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hp : n.Prime <;> simp [hp, hprime, mul_sub]

theorem charge_identity (shell : Shell) (N : ℕ) (H : ℕ → ℝ) (I : ℝ) :
    charge shell N =
      - (1 - ordinaryLossRatio shell N) * I * nativeScale shell N +
        detectionError shell N H + centeredLoss shell N I -
        (reflected shell N H - I * nativeScale shell N) := by
  have hpoint : ∀ n, actualSource shell N n =
      primeSource shell N n - lossSource shell N n := by
    intro n
    unfold lossSource
    ring
  have hsum : reflected shell N (actualSource shell N) =
      reflected shell N (primeSource shell N) - reflected shell N (lossSource shell N) := by
    simp only [reflected, hpoint, mul_sub, Finset.sum_sub_distrib]
  unfold charge centeredLoss detectionError
  rw [hsum]
  ring

def leanMassDensity : ℝ := 23650126254228 / (10^14 : ℝ)

/-- The existing sharp loss certificate applied to the actual projected
source. This is the same mass argument as the local remainder supplement. -/
theorem actual_mass_lower (s : Shell) {ε : ℝ} (hε : 0 < ε) :
    EventuallyEven (fun N => (leanMassDensity - ε) * shellLength s N ≤
      plainMass (actualSource s) N) := by
  apply eventuallyEven_of_atTop
  let η := ε / 4
  have hη : 0 < η := by dsimp [η]; positivity
  filter_upwards [unprojectedCompositeLoss_certificate_eventually_le s hη,
    sourceShell_prime_log_mass_lower s hη,
    source_prime_unit_deletion_eventually_small s hη,
    eventually_ge_atTop (1 : ℕ)] with N hloss hprime hdelete hN
  have hlen : 0 ≤ shellLength s N := (shellLength_pos s (by omega)).le
  have hunit := actualSource_mass_lower_of_unprojected s N (by omega)
  rw [← actual_plainMass_eq_Icc s N, unprojectedSource_sum_eq_prime_sub_loss] at hunit
  have hidentity : leanMassDensity =
      1 - 76349873745772 / (10^14 : ℝ) := by norm_num [leanMassDensity]
  have hcoeff : leanMassDensity - ε ≤
      1 - 76349873745772 / (10^14 : ℝ) - 3 * η := by
    dsimp [η]
    rw [hidentity]
    linarith only [hε]
  have hscale := mul_le_mul_of_nonneg_right hcoeff hlen
  nlinarith only [hunit, hloss, hprime, hdelete, hscale]

def b5Price : ℝ := 244 / 100000
def b6Price : ℝ := 58 / 100000
def h34Price : ℝ := 92 / 10000000
def restThreshold : ℝ := -519292 / 10000000
def newThreshold : ℝ := -489 / 10000
def yCredit : ℝ := 17 / 10000000
def nonYThreshold : ℝ := -519275 / 10000000
def interiorThreshold : ℝ := 197 / 100000000
def smallBoxPrice : ℝ := 1114 / 10000000000
def afterSmallBox : ℝ := 18586 / 10000000000

theorem three_prices_sum : b5Price + b6Price + h34Price = 30292 / 10000000 := by
  norm_num [b5Price, b6Price, h34Price]

theorem local_budget_arithmetic : smallBoxPrice + afterSmallBox = interiorThreshold := by
  norm_num [smallBoxPrice, afterSmallBox, interiorThreshold]

theorem y_credit_of_partition (U reference charge interior edge box : ℝ)
    (hU : 0 ≤ U)
    (hidentity : charge = -reference + interior + edge)
    (href : 370 / 100000000 * U ≤ reference)
    (hedge : edge ≤ 2 / 100000000 * U)
    (hbox : box ≤ smallBoxPrice * U)
    (hremaining : interior - box ≤ afterSmallBox * U) :
    charge ≤ -yCredit * U := by
  unfold yCredit smallBoxPrice afterSmallBox at *
  linarith only [hU, hidentity, href, hedge, hbox, hremaining]

theorem eventual_y_credit_of_partition (s : Shell) (reference interior edge box : ℕ → ℝ)
    (hidentity : EventuallyEven fun N => charge s N = -reference N + interior N + edge N)
    (href : EventuallyEven fun N => 370 / 100000000 * nativeScale s N ≤ reference N)
    (hedge : EventuallyEven fun N => edge N ≤ 2 / 100000000 * nativeScale s N)
    (hbox : EventuallyEven fun N => box N ≤ smallBoxPrice * nativeScale s N)
    (hremaining : EventuallyEven fun N => interior N - box N ≤ afterSmallBox * nativeScale s N) :
    EventuallyEven fun N => charge s N ≤ -yCredit * nativeScale s N := by
  apply EventuallyEven.mono ((eventuallyEven_ge 2).and
    (hidentity.and (href.and (hedge.and (hbox.and hremaining)))))
  intro N hN
  obtain ⟨hN2, hid, hrefN, hedgeN, hboxN, hremN⟩ := hN
  have hscale : 0 ≤ nativeScale s N :=
    div_nonneg (mainScale_pos s (by omega)).le (Real.log_natCast_nonneg N)
  exact y_credit_of_partition _ _ _ _ _ _ hscale hid hrefN hedgeN hboxN hremN

theorem new_bound_of_rest (U Tnew B5 B6 H34 : ℝ)
    (h5 : B5 ≤ b5Price * U) (h6 : B6 ≤ b6Price * U) (h34 : H34 ≤ h34Price * U)
    (hrest : Tnew - B5 - B6 - H34 ≤ restThreshold * U) :
    Tnew ≤ newThreshold * U := by
  unfold b5Price b6Price h34Price restThreshold newThreshold at *
  linarith only [h5, h6, h34, hrest]

theorem rest_bound_of_y (U Trest Ty : ℝ)
    (hy : Ty ≤ -yCredit * U) (hcomp : Trest - Ty ≤ nonYThreshold * U) :
    Trest ≤ restThreshold * U := by
  unfold restThreshold yCredit nonYThreshold at *
  linarith only [hy, hcomp]

theorem eventual_new_bound_of_y (s : Shell) (Tnew B5 B6 H34 : ℕ → ℝ)
    (h5 : EventuallyEven fun N => B5 N ≤ b5Price * nativeScale s N)
    (h6 : EventuallyEven fun N => B6 N ≤ b6Price * nativeScale s N)
    (h34 : EventuallyEven fun N => H34 N ≤ h34Price * nativeScale s N)
    (hy : EventuallyEven fun N => charge s N ≤ -yCredit * nativeScale s N)
    (hcomp : EventuallyEven fun N =>
      Tnew N - B5 N - B6 N - H34 N - charge s N ≤ nonYThreshold * nativeScale s N) :
    EventuallyEven fun N => Tnew N ≤ newThreshold * nativeScale s N := by
  apply EventuallyEven.mono (h5.and (h6.and (h34.and (hy.and hcomp))))
  intro N hN
  obtain ⟨h5N, h6N, h34N, hyN, hcN⟩ := hN
  exact new_bound_of_rest _ _ _ _ _ h5N h6N h34N (rest_bound_of_y _ _ _ hyN hcN)

/-- The numerical margin in the semiprime-reduction paper, assuming its
ordinary ledger formula and the stated upper bound for the short coefficient. -/
theorem semiprime_ledger_margin
    (P mass kappa Tscaled pairs : ℝ)
    (hP : 0 < P) (hk : kappa ≤ 677396824 / 10^9)
    (hm : (leanMassDensity - 1 / 10^6) * P ≤ mass)
    (hT : Tscaled ≤ newThreshold * P)
    (hledger : (1 - kappa) * mass - Tscaled -
      (5421415744659378883 / 43312326750000000000 + 8 / 10^6 + 1 / 10^6) * P ≤ pairs) :
    (16 / 10^6 : ℝ) * P ≤ pairs ∧ 0 < pairs := by
  have hnonneg : 0 ≤ (1 - 677396824 / (10^9 : ℝ)) := by norm_num
  have hmpos : 0 ≤ mass := (mul_nonneg (by norm_num [leanMassDensity]) hP.le).trans hm
  have hm' := mul_le_mul_of_nonneg_left hm hnonneg
  have hk' := mul_le_mul_of_nonneg_right (sub_le_sub_left hk 1) hmpos
  have hn : (16 / 10^6 : ℝ) ≤
      (1 - 677396824 / 10^9) * (leanMassDensity - 1 / 10^6) - newThreshold -
        (5421415744659378883 / 43312326750000000000 + 8 / 10^6 + 1 / 10^6) := by
    norm_num [leanMassDensity, newThreshold]
  have hn' := mul_le_mul_of_nonneg_right hn hP.le
  have hpair : (16 / 10^6 : ℝ) * P ≤ pairs := by
    nlinarith only [hm', hk', hn', hT, hledger]
  exact ⟨hpair, (mul_pos (by norm_num) hP).trans_le hpair⟩

/-- Terminal interface for the new coordinate. The semiprime ledger itself,
the three analytic prices, and the two signed remainder estimates are all
explicit premises. The sharper lower bound for the actual mass is internal. -/
theorem eventual_prime_pairs_of_semiprime_ledger
    (s : Shell) (κ : ℝ) (Tnew B5 B6 H34 : ℕ → ℝ)
    (hκ : κ ≤ 677396824 / 10^9)
    (h5 : EventuallyEven fun N => B5 N ≤ b5Price * nativeScale s N)
    (h6 : EventuallyEven fun N => B6 N ≤ b6Price * nativeScale s N)
    (h34 : EventuallyEven fun N => H34 N ≤ h34Price * nativeScale s N)
    (hy : EventuallyEven fun N => charge s N ≤ -yCredit * nativeScale s N)
    (hcomp : EventuallyEven fun N =>
      Tnew N - B5 N - B6 N - H34 N - charge s N ≤ nonYThreshold * nativeScale s N)
    (hledger : EventuallyEven fun N =>
      (1 - κ) * (singularSeries N * plainMass (actualSource s) N) -
        Real.log N * Tnew N -
        (5421415744659378883 / 43312326750000000000 + 8 / 10^6 + 1 / 10^6) *
          mainScale s N ≤ primePairMass s N) :
    EventuallyEven fun N =>
      (16 / 10^6 : ℝ) * mainScale s N ≤ primePairMass s N ∧
        0 < primePairMass s N ∧ Represents N := by
  let hT := eventual_new_bound_of_y s Tnew B5 B6 H34 h5 h6 h34 hy hcomp
  have hm := actual_mass_lower s (show (0 : ℝ) < 1/10^6 by norm_num)
  apply EventuallyEven.mono ((eventuallyEven_ge 2).and (hT.and (hm.and hledger)))
  intro N hN
  obtain ⟨hN2, hTN, hmN, hLN⟩ := hN
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hmul := mul_le_mul_of_nonneg_left hmN (singularSeries_pos N).le
  have hmass : (leanMassDensity - 1/10^6) * mainScale s N ≤
      singularSeries N * plainMass (actualSource s) N := by
    rw [mainScale]
    nlinarith only [hmul]
  have ht : Real.log N * Tnew N ≤ newThreshold * mainScale s N := by
    rw [nativeScale, ← mul_div_assoc] at hTN
    exact mul_comm (Tnew N) (Real.log N) ▸ (le_div_iff₀ hlog).mp hTN
  obtain ⟨hlo, hpos⟩ := semiprime_ledger_margin _ _ _ _ _
    (mainScale_pos s (by omega)) hκ hmass ht hLN
  exact ⟨hlo, hpos, represents_of_positive_mass s N hpos⟩

end GoldbachChowla.YWindow
