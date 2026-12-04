import GoldbachChowla.Analytic.SourcePrimeCellCoordinates

/-! The actual nonnegative loss in a fixed certificate cell, summed over
literal prime boxes and the literal remaining-prime shell.  The finite
bound separates the actual theta shell and the already proved logarithmic
harmonic box mass; it does not assert the full source-mass theorem.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Topology

namespace GoldbachChowla

open Filter Finset Real

variable {r : ℕ}

def sourcePrimeLastAxis (s : Shell) (N : ℕ) (x : Fin r → ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊s.left*N/sourceFreePrimeProduct x⌋₊
    ⌊s.right*N/sourceFreePrimeProduct x⌋₊).filter Nat.Prime

def sourceCellLower (m r : ℕ) (t : List ℕ) (δ : ℝ) : Fin r → ℝ :=
  fun i => (t.getD i 0 : ℝ)/m-δ

def sourceCellUpper (m r : ℕ) (t : List ℕ) : Fin r → ℝ :=
  fun i => ((t.getD i 0 : ℝ)+1)/m

def sourceCellHeight (m r : ℕ) (t : List ℕ) : ℝ :=
  (Certificate.cellCharge m t : ℝ)/Certificate.scale*(m : ℝ)^r

def sourcePrimeCellBoxMass (s : Shell) (N m r : ℕ) (t : List ℕ) (δ : ℝ) : ℝ :=
  ∑ x ∈ PrimeHarmonic.primeHarmonicBox N (sourceCellLower m r t δ) (sourceCellUpper m r t),
    ∑ q ∈ sourcePrimeLastAxis s N x,
      if sourcePrimeTupleCoordinates x q ∈ Certificate.halfOpenProjectionCell m r t
      then sourcePrimeTupleLoss x q else 0

theorem sourceCellHeight_nonneg (m r : ℕ) (t : List ℕ) : 0 ≤ sourceCellHeight m r t := by
  unfold sourceCellHeight
  positivity

theorem sourcePrimeCellBoxMass_nonneg (s : Shell) (N m r : ℕ) (t : List ℕ) (δ : ℝ) :
    0 ≤ sourcePrimeCellBoxMass s N m r t δ := by
  unfold sourcePrimeCellBoxMass
  apply Finset.sum_nonneg
  intro x hx
  apply Finset.sum_nonneg
  intro q hq
  split_ifs
  · exact sourcePrimeTupleLoss_nonneg x q
  · exact le_rfl

theorem mem_sourcePrimeLastAxis_iff (s : Shell) (N : ℕ) (x : Fin r → ℕ)
    (hM : 0 < sourceFreePrimeProduct x) (q : ℕ) :
    q ∈ sourcePrimeLastAxis s N x ↔ q.Prime ∧ shellMem s N (sourcePrimeTupleProduct x q) := by
  have hMp : (0 : ℝ) < sourceFreePrimeProduct x := by exact_mod_cast hM
  have hr : 0 < s.right := s.left_pos.trans s.left_lt_right
  have hl0 : 0 ≤ s.left*(N : ℝ)/sourceFreePrimeProduct x :=
    div_nonneg (mul_nonneg s.left_pos.le (Nat.cast_nonneg N)) hMp.le
  have hu0 : 0 ≤ s.right*(N : ℝ)/sourceFreePrimeProduct x :=
    div_nonneg (mul_nonneg hr.le (Nat.cast_nonneg N)) hMp.le
  simp only [sourcePrimeLastAxis, Finset.mem_filter, Finset.mem_Ioc,
    Nat.floor_lt hl0, Nat.le_floor_iff hu0, shellMem,
    sourcePrimeTupleProduct, Nat.cast_mul]
  constructor
  · rintro ⟨⟨hl, hu⟩, hp⟩
    exact ⟨hp, by simpa only [mul_comm] using (div_lt_iff₀ hMp).mp hl,
      by simpa only [mul_comm] using (le_div_iff₀ hMp).mp hu⟩
  · rintro ⟨hp, hl, hu⟩
    exact ⟨⟨(div_lt_iff₀ hMp).mpr (by simpa only [mul_comm] using hl),
      (le_div_iff₀ hMp).mpr (by simpa only [mul_comm] using hu)⟩, hp⟩

theorem sourcePrimeLastAxis_log_sum (s : Shell) (N : ℕ) (x : Fin r → ℕ) :
    (∑ q ∈ sourcePrimeLastAxis s N x, Real.log q) =
      primeThetaShellMass s N (sourceFreePrimeProduct x) := rfl

theorem sourceFreePrimeProduct_le_power_of_box (N : ℕ) (hN : (1 : ℝ) < N)
    (a b : Fin r → ℝ) (hb : (∑ i, b i) ≤ (15/16 : ℝ))
    (x : Fin r → ℕ) (hx : x ∈ PrimeHarmonic.primeHarmonicBox N a b) :
    (sourceFreePrimeProduct x : ℝ) ≤ (N : ℝ)^(15/16 : ℝ) := by
  have hcoords := (PrimeHarmonic.mem_primeHarmonicBox_iff hN).mp hx
  have hprime : ∀ i, (x i).Prime := fun i => (hcoords i).1
  have hMp : (0 : ℝ) < sourceFreePrimeProduct x := by
    exact_mod_cast sourceFreePrimeProduct_pos x hprime
  have hNp : (0 : ℝ) < N := zero_lt_one.trans hN
  have hLn : 0 < Real.log (N : ℝ) := Real.log_pos hN
  apply (Real.le_rpow_iff_log_le hMp hNp).mpr
  rw [sourceFreePrimeProduct_log x hprime]
  calc
    _ ≤ ∑ i, b i*Real.log N := by
      apply Finset.sum_le_sum
      intro i hi
      exact (div_le_iff₀ hLn).mp (hcoords i).2.2
    _ = (∑ i, b i)*Real.log N := (Finset.sum_mul _ _ _).symm
    _ ≤ (15/16 : ℝ)*Real.log N := mul_le_mul_of_nonneg_right hb hLn.le

/-- Exact finite summation of the actual positive loss in an original cell.
The displayed theta bound is applied at the actual remaining-prime scale;
it will be supplied by `primeThetaShellMass_uniform_relative`. -/
theorem sourcePrimeCellBoxMass_le_theta_box
    (s : Shell) (N m r : ℕ) (t : List ℕ) (δ η : ℝ)
    (hm : 8 ≤ m) (ht : t.length = r) (hbudget : t.sum+t.getLastD 0 < m)
    (hN : (1 : ℝ) < N) (hL : 0 < Real.log (s.left*N))
    (hb : (∑ i, sourceCellUpper m r t i) ≤ (15/16 : ℝ))
    (hθ : ∀ M : ℕ, 0 < M → (M : ℝ) ≤ (N : ℝ)^(15/16 : ℝ) →
      primeThetaShellMass s N M ≤ (1+η)*(shellLength s N/M)) :
    sourcePrimeCellBoxMass s N m r t δ ≤
      (1+η)*shellLength s N*
        (sourceCellHeight m r t*(Real.log N/Real.log (s.left*N))^r*
          PrimeHarmonic.primeLogHarmonicBoxSum N
            (sourceCellLower m r t δ) (sourceCellUpper m r t)) := by
  let B := PrimeHarmonic.primeHarmonicBox N (sourceCellLower m r t δ) (sourceCellUpper m r t)
  let Q := sourceCellHeight m r t
  let L := Real.log (s.left*N)
  have hQ : 0 ≤ Q := sourceCellHeight_nonneg m r t
  have hNp : (0 : ℝ) < N := zero_lt_one.trans hN
  have hLn : 0 < Real.log (N : ℝ) := Real.log_pos hN
  have hinner (x : Fin r → ℕ) (hx : x ∈ B) :
      (∑ q ∈ sourcePrimeLastAxis s N x,
        if sourcePrimeTupleCoordinates x q ∈ Certificate.halfOpenProjectionCell m r t
        then sourcePrimeTupleLoss x q else 0) ≤
      Q/L^r*(∏ i, Real.log (x i))*primeThetaShellMass s N (sourceFreePrimeProduct x) := by
    have hcoords := (PrimeHarmonic.mem_primeHarmonicBox_iff hN).mp hx
    have hprime : ∀ i, (x i).Prime := fun i => (hcoords i).1
    have hM := sourceFreePrimeProduct_pos x hprime
    calc
      _ ≤ ∑ q ∈ sourcePrimeLastAxis s N x, Q/L^r*(∏ i, Real.log (x i))*Real.log q := by
        apply Finset.sum_le_sum
        intro q hq
        have hmem := (mem_sourcePrimeLastAxis_iff s N x hM q).mp hq
        have hden : L ≤ Real.log (sourcePrimeTupleProduct x q) :=
          Real.log_le_log (mul_pos s.left_pos hNp) hmem.2.1.le
        split_ifs with hcell
        · calc
            _ ≤ Q/L^r*(Real.log q*∏ i, Real.log (x i)) :=
              sourcePrimeTupleLoss_le_cellCharge m hm t ht hbudget x q hcell L hL hden
            _ = _ := by ring
        · exact mul_nonneg
            (mul_nonneg (div_nonneg hQ (pow_nonneg hL.le _))
              (Finset.prod_nonneg fun i hi => Real.log_natCast_nonneg _))
            (Real.log_natCast_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, sourcePrimeLastAxis_log_sum]
  have hsum : sourcePrimeCellBoxMass s N m r t δ ≤
      (Q/L^r*(1+η)*shellLength s N)*
        (∑ x ∈ B, (∏ i, Real.log (x i))/(sourceFreePrimeProduct x : ℝ)) := by
    unfold sourcePrimeCellBoxMass
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    have hcoords := (PrimeHarmonic.mem_primeHarmonicBox_iff hN).mp hx
    have hprime : ∀ i, (x i).Prime := fun i => (hcoords i).1
    have hMpwr := sourceFreePrimeProduct_le_power_of_box N hN _ _ hb x hx
    have hcoef : 0 ≤ Q/L^r*(∏ i, Real.log (x i)) :=
      mul_nonneg (div_nonneg hQ (pow_nonneg hL.le _))
        (Finset.prod_nonneg fun i hi => Real.log_natCast_nonneg _)
    calc
      _ ≤ Q/L^r*(∏ i, Real.log (x i))*primeThetaShellMass s N (sourceFreePrimeProduct x) :=
        hinner x hx
      _ ≤ Q/L^r*(∏ i, Real.log (x i))*((1+η)*(shellLength s N/sourceFreePrimeProduct x)) :=
        mul_le_mul_of_nonneg_left (hθ _ (sourceFreePrimeProduct_pos x hprime) hMpwr) hcoef
      _ = _ := by ring
  have hform := PrimeHarmonic.primeLogHarmonicBoxSum_eq_weighted_product (ι := Fin r) N
    (sourceCellLower m r t δ) (sourceCellUpper m r t)
  simp only [Fintype.card_fin] at hform
  have hweighted : (∑ x ∈ B, (∏ i, Real.log (x i))/(sourceFreePrimeProduct x : ℝ)) =
      (Real.log N)^r*PrimeHarmonic.primeLogHarmonicBoxSum N
        (sourceCellLower m r t δ) (sourceCellUpper m r t) := by
    have hh := (eq_div_iff (pow_ne_zero r hLn.ne')).mp hform
    simpa only [sourceFreePrimeProduct, B, mul_comm] using hh.symm
  rw [hweighted] at hsum
  apply hsum.trans_eq
  dsimp [Q, L]
  rw [div_pow]
  ring

end GoldbachChowla
