import Fractional.GlobalIntegral
import GoldbachChowla.Analytic.PrimeLogHarmonicBoxes
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Genuine logarithmic-prime harmonic sums of the continuous kernel.
The comparison uses uniformly fine *fixed* rectangles, and the elementary
Mertens box theorem. No desired weighted limit is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open MeasureTheory Filter
open scoped Interval BigOperators Topology Classical

namespace GoldbachChowla.PublicSupplement.Fractional

theorem consecutive_Ioc_cover (q : ℕ→ℝ) (n : ℕ) :
    Set.Ioc (q 0) (q n) ⊆ ⋃ i ∈ Finset.range n, Set.Ioc (q i) (q (i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (Set.Ioc_subset_Ioc_union_Ioc :
      Set.Ioc (q 0) (q (n+1)) ⊆ Set.Ioc (q 0) (q n) ∪ Set.Ioc (q n) (q (n+1)))
    exact h.trans (by simpa [Finset.range_add_one] using
      Set.union_subset_union_right (Set.Ioc (q n) (q (n+1))) ih)

def gridNode (a b : ℝ) (n i : ℕ) : ℝ := a + (i : ℝ) * ((b-a)/(n : ℝ))

theorem gridNode_zero (a b : ℝ) (n : ℕ) : gridNode a b n 0 = a := by
  simp [gridNode]

theorem gridNode_last (a b : ℝ) {n : ℕ} (hn : 0<n) : gridNode a b n n = b := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold gridNode
  field_simp
  ring

theorem gridNode_step (a b : ℝ) (n i : ℕ) :
    gridNode a b n (i+1)-gridNode a b n i = (b-a)/(n : ℝ) := by
  unfold gridNode
  push_cast
  ring

theorem gridNode_mono {a b : ℝ} (hab : a≤b) (n : ℕ) {i j : ℕ} (hij : i≤j) :
    gridNode a b n i ≤ gridNode a b n j := by
  have hm : 0 ≤ (b-a)/(n : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)
  have hij' : (i : ℝ)≤j := by exact_mod_cast hij
  simpa only [gridNode,add_comm] using
    add_le_add_left (mul_le_mul_of_nonneg_right hij' hm) a

theorem gridNode_lt_succ {a b : ℝ} (hab : a<b) {n : ℕ} (hn : 0<n) (i : ℕ) :
    gridNode a b n i < gridNode a b n (i+1) := by
  have hh : 0 < (b-a)/(n : ℝ) := div_pos (sub_pos.mpr hab) (by exact_mod_cast hn)
  have hs := gridNode_step a b n i
  linarith

theorem gridNode_mem {a b : ℝ} (hab : a≤b) {n i : ℕ} (hn : 0<n) (hi : i≤n) :
    gridNode a b n i ∈ Set.Icc a b := by
  constructor
  · simpa only [gridNode_zero] using gridNode_mono hab n (Nat.zero_le i)
  · simpa only [gridNode_last a b hn] using gridNode_mono hab n hi

theorem continuous_inner_integral (F : ℝ×ℝ→ℝ) (hF : Continuous F) (r s : ℝ) :
    Continuous (fun x => ∫ y in r..s, F (x,y)) := by
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x y => F (x,y)) (μ := volume) hF r s

theorem continuous_double_integral_partition (F : ℝ×ℝ→ℝ) (hF : Continuous F)
    (a b : ℝ) {n : ℕ} (hn : 0<n) :
    (∫ x in a..b, ∫ y in a..b, F (x,y)) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ∫ x in gridNode a b n i..gridNode a b n (i+1),
          ∫ y in gridNode a b n j..gridNode a b n (j+1), F (x,y) := by
  have hi (x : ℝ) :
      (∫ y in a..b, F (x,y)) = ∑ j ∈ Finset.range n,
        ∫ y in gridNode a b n j..gridNode a b n (j+1), F (x,y) := by
    have hc : Continuous (fun y => F (x,y)) := hF.comp (continuous_const.prodMk continuous_id)
    simpa only [gridNode_zero, gridNode_last a b hn] using
      (intervalIntegral.sum_integral_adjacent_intervals
        (fun j (_ : j<n) => hc.intervalIntegrable (μ := volume) (gridNode a b n j)
          (gridNode a b n (j+1)))).symm
  have ho := intervalIntegral.sum_integral_adjacent_intervals
    (fun i (_ : i<n) => (continuous_inner_integral F hF a b).intervalIntegrable (μ := volume)
      (gridNode a b n i) (gridNode a b n (i+1)))
  rw [gridNode_zero, gridNode_last a b hn] at ho
  rw [← ho]
  apply Finset.sum_congr rfl
  intro i hi'
  calc
    _ = ∫ x in gridNode a b n i..gridNode a b n (i+1),
        ∑ j ∈ Finset.range n,
          ∫ y in gridNode a b n j..gridNode a b n (j+1), F (x,y) := by
      apply intervalIntegral.integral_congr
      intro x hx
      exact hi x
    _ = _ := intervalIntegral.integral_finsetSum
      (fun j hj => (continuous_inner_integral F hF _ _).intervalIntegrable _ _)

theorem constant_le_double_integral (F : ℝ×ℝ→ℝ) (hF : Continuous F)
    {u v r s c : ℝ} (huv : u≤v) (hrs : r≤s)
    (hc : ∀ x ∈ Set.Icc u v, ∀ y ∈ Set.Icc r s, c≤F (x,y)) :
    c*(v-u)*(s-r) ≤ ∫ x in u..v, ∫ y in r..s, F (x,y) := by
  have hi (x : ℝ) (hx : x∈Set.Icc u v) :
      c*(s-r) ≤ ∫ y in r..s, F (x,y) := by
    have hc' : Continuous (fun y => F (x,y)) := hF.comp (continuous_const.prodMk continuous_id)
    have h := intervalIntegral.integral_mono_on (μ := volume) hrs (intervalIntegrable_const)
      (hc'.intervalIntegrable (μ := volume) r s) (hc x hx)
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h
  have h := intervalIntegral.integral_mono_on (μ := volume) huv (intervalIntegrable_const)
    ((continuous_inner_integral F hF r s).intervalIntegrable (μ := volume) u v) hi
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm, mul_left_comm,
    mul_assoc] using h

theorem fine_grid_oscillation (F : ℝ×ℝ→ℝ) (hF : Continuous F)
    {a b η : ℝ} (hab : a<b) (hη : 0<η) :
    ∃ n : ℕ, 0<n ∧ ∀ i<n, ∀ j<n,
      ∀ x ∈ Set.Icc (gridNode a b n i) (gridNode a b n (i+1)),
      ∀ y ∈ Set.Icc (gridNode a b n j) (gridNode a b n (j+1)),
      |F (x,y)-F (gridNode a b n i,gridNode a b n j)| < η := by
  have hu := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    (hF.continuousOn : ContinuousOn F (Set.Icc a b ×ˢ Set.Icc a b))
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp hu η hη
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/δ)
  have hn0 : 0<n := by
    have hratio : 0<(b-a)/δ := div_pos (sub_pos.mpr hab) hδ
    have hn' : (0 : ℝ)<n := hratio.trans hn
    exact_mod_cast hn'
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn0
  have hmesh : (b-a)/(n : ℝ)<δ := by
    apply (div_lt_iff₀ hnR).2
    have h := (div_lt_iff₀ hδ).1 hn
    nlinarith
  refine ⟨n,hn0,?_⟩
  intro i hi j hj x hx y hy
  have hi0 := gridNode_mem hab.le hn0 (by omega : i≤n)
  have hi1 := gridNode_mem hab.le hn0 (by omega : i+1≤n)
  have hj0 := gridNode_mem hab.le hn0 (by omega : j≤n)
  have hj1 := gridNode_mem hab.le hn0 (by omega : j+1≤n)
  have hx' : x∈Set.Icc a b := ⟨hi0.1.trans hx.1,hx.2.trans hi1.2⟩
  have hy' : y∈Set.Icc a b := ⟨hj0.1.trans hy.1,hy.2.trans hj1.2⟩
  have hdist : dist (x,y) (gridNode a b n i,gridNode a b n j)<δ := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      have hs := gridNode_step a b n i
      linarith only [hx.2,hmesh,hs]
    · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
      have hs := gridNode_step a b n j
      linarith only [hy.2,hmesh,hs]
  exact hclose (x,y) ⟨hx',hy'⟩ _ ⟨hi0,hj0⟩ hdist

def gridUpperCoeff (F : ℝ×ℝ→ℝ) (a b : ℝ) (n : ℕ) (η : ℝ) (ij : ℕ×ℕ) : ℝ :=
  F (gridNode a b n ij.1,gridNode a b n ij.2)+η

theorem gridUpperMass_le_integral (F : ℝ×ℝ→ℝ) (hF : Continuous F)
    {a b η : ℝ} (hab : a<b) {n : ℕ} (hn : 0<n)
    (hosc : ∀ i<n, ∀ j<n,
      ∀ x ∈ Set.Icc (gridNode a b n i) (gridNode a b n (i+1)),
      ∀ y ∈ Set.Icc (gridNode a b n j) (gridNode a b n (j+1)),
      |F (x,y)-F (gridNode a b n i,gridNode a b n j)| < η) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      gridUpperCoeff F a b n η (i,j)*((b-a)/(n : ℝ))*((b-a)/(n : ℝ))) ≤
      (∫ x in a..b, ∫ y in a..b, F (x,y)) + 2*η*(b-a)^2 := by
  have hcell (i : ℕ) (hi : i<n) (j : ℕ) (hj : j<n) :
      gridUpperCoeff F a b n η (i,j)*((b-a)/(n : ℝ))*((b-a)/(n : ℝ)) ≤
        (∫ x in gridNode a b n i..gridNode a b n (i+1),
          ∫ y in gridNode a b n j..gridNode a b n (j+1), F (x,y)) +
        2*η*((b-a)/(n : ℝ))*((b-a)/(n : ℝ)) := by
    have h := constant_le_double_integral F hF
      (gridNode_lt_succ hab hn i).le (gridNode_lt_succ hab hn j).le
      (c := F (gridNode a b n i,gridNode a b n j)-η) (by
        intro x hx y hy
        have hh := (abs_lt.mp (hosc i hi j hj x hx y hy)).1
        linarith)
    rw [gridNode_step,gridNode_step] at h
    calc
      _ = (F (gridNode a b n i,gridNode a b n j)-η)*
          ((b-a)/(n : ℝ))*((b-a)/(n : ℝ)) +
          2*η*((b-a)/(n : ℝ))*((b-a)/(n : ℝ)) := by
        unfold gridUpperCoeff
        ring
      _ ≤ _ := by linarith only [h]
  have hsum := Finset.sum_le_sum (s := Finset.range n) (fun i hi =>
    Finset.sum_le_sum (s := Finset.range n) (fun j hj =>
      hcell i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)))
  have hconst : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      2*η*((b-a)/(n : ℝ))*((b-a)/(n : ℝ))) = 2*η*(b-a)^2 := by
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have hn' : (n : ℝ)≠0 := by exact_mod_cast hn.ne'
    field_simp
  simpa only [Finset.sum_add_distrib,hconst,
    ← continuous_double_integral_partition F hF a b hn] using hsum

def gridBoxLower (a b : ℝ) (n : ℕ) (ij : ℕ×ℕ) : Fin 2→ℝ :=
  ![gridNode a b n ij.1,gridNode a b n ij.2]

def gridBoxUpper (a b : ℝ) (n : ℕ) (ij : ℕ×ℕ) : Fin 2→ℝ :=
  ![gridNode a b n (ij.1+1),gridNode a b n (ij.2+1)]

def primeLogPoint (N : ℕ) (p : Fin 2→ℕ) : ℝ×ℝ :=
  (Real.log (p 0)/Real.log N,Real.log (p 1)/Real.log N)

def continuousPrimeLogSum (F : ℝ×ℝ→ℝ) (a b : ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ GoldbachChowla.PrimeHarmonic.primeHarmonicBox N
      (fun _ : Fin 2 => a) (fun _ => b),
    F (primeLogPoint N p)*∏ i, (Real.log (p i)/(p i : ℝ))/Real.log N

/-- Every nonnegative continuous test function on a fixed positive square
pays its actual ordinary double integral. The finite majorants are constructed
here, rather than supplied as a weighted-limit assumption. -/
theorem continuousPrimeLogSum_eventually_le (F : ℝ×ℝ→ℝ) (hF : Continuous F)
    {a b : ℝ} (ha : 0<a) (hab : a<b)
    (hFn : ∀ x∈Set.Icc a b, ∀ y∈Set.Icc a b, 0≤F (x,y))
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, continuousPrimeLogSum F a b N ≤
      (∫ x in a..b, ∫ y in a..b, F (x,y))+ε := by
  let η : ℝ := ε/(8*((b-a)^2+1))
  have hη : 0<η := div_pos hε (by positivity)
  have hηeq : η*(8*((b-a)^2+1))=ε := by
    dsimp [η]
    field_simp
  have herror : 2*η*(b-a)^2 < ε/2 := by
    nlinarith [mul_nonneg hη.le (sq_nonneg (b-a))]
  obtain ⟨n,hn,hosc⟩ := fine_grid_oscillation F hF hab hη
  let S := (Finset.range n).product (Finset.range n)
  let A := gridBoxLower a b n
  let B := gridBoxUpper a b n
  let C := gridUpperCoeff F a b n η
  have hAn : ∀ ij∈S, ∀ k, 0<A ij k := by
    intro ij hij k
    have hij' := Finset.mem_product.mp hij
    have hi := gridNode_mem hab.le hn (Nat.le_of_lt (Finset.mem_range.mp hij'.1))
    have hj := gridNode_mem hab.le hn (Nat.le_of_lt (Finset.mem_range.mp hij'.2))
    fin_cases k
    · exact ha.trans_le hi.1
    · exact ha.trans_le hj.1
  have hAB : ∀ ij∈S, ∀ k, A ij k<B ij k := by
    intro ij hij k
    fin_cases k
    · exact gridNode_lt_succ hab hn ij.1
    · exact gridNode_lt_succ hab hn ij.2
  have hCn : ∀ ij∈S, 0≤C ij := by
    intro ij hij
    have hij' := Finset.mem_product.mp hij
    have hi := gridNode_mem hab.le hn (Nat.le_of_lt (Finset.mem_range.mp hij'.1))
    have hj := gridNode_mem hab.le hn (Nat.le_of_lt (Finset.mem_range.mp hij'.2))
    exact add_nonneg (hFn _ hi _ hj) hη.le
  have hdom : ∀ᶠ N : ℕ in atTop, ∀ p∈
      GoldbachChowla.PrimeHarmonic.primeHarmonicBox N
        (fun _ : Fin 2 => a) (fun _ => b),
      F (primeLogPoint N p) ≤ ∑ ij∈S,
        if p∈GoldbachChowla.PrimeHarmonic.primeHarmonicBox N (A ij) (B ij)
        then C ij else 0 := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hN1 : (1 : ℝ)<N := by exact_mod_cast hN
    intro p hp
    have hp' := (GoldbachChowla.PrimeHarmonic.mem_primeHarmonicBox_iff hN1).1 hp
    have hx : (primeLogPoint N p).1∈Set.Ioc (gridNode a b n 0) (gridNode a b n n) := by
      simpa only [gridNode_zero,gridNode_last a b hn,primeLogPoint,Set.mem_Ioc] using (hp' 0).2
    have hy : (primeLogPoint N p).2∈Set.Ioc (gridNode a b n 0) (gridNode a b n n) := by
      simpa only [gridNode_zero,gridNode_last a b hn,primeLogPoint,Set.mem_Ioc] using (hp' 1).2
    have hx' := consecutive_Ioc_cover (gridNode a b n) n hx
    have hy' := consecutive_Ioc_cover (gridNode a b n) n hy
    rcases Set.mem_iUnion.mp hx' with ⟨i,hx'⟩
    rcases Set.mem_iUnion.mp hx' with ⟨hi,hxi⟩
    rcases Set.mem_iUnion.mp hy' with ⟨j,hy'⟩
    rcases Set.mem_iUnion.mp hy' with ⟨hj,hyj⟩
    have hij : (i,j)∈S := Finset.mem_product.mpr ⟨hi,hj⟩
    have hpcell : p∈GoldbachChowla.PrimeHarmonic.primeHarmonicBox N (A (i,j)) (B (i,j)) := by
      apply (GoldbachChowla.PrimeHarmonic.mem_primeHarmonicBox_iff hN1).2
      intro k
      fin_cases k
      · exact ⟨(hp' 0).1,hxi⟩
      · exact ⟨(hp' 1).1,hyj⟩
    have hf : F (primeLogPoint N p)≤C (i,j) := by
      have h := (abs_lt.mp (hosc i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
        _ ⟨hxi.1.le,hxi.2⟩ _ ⟨hyj.1.le,hyj.2⟩)).2
      change F ((primeLogPoint N p).1,(primeLogPoint N p).2)≤
        F (gridNode a b n i,gridNode a b n j)+η
      linarith
    calc
      F (primeLogPoint N p) ≤ C (i,j) := hf
      _ = (if p∈GoldbachChowla.PrimeHarmonic.primeHarmonicBox N (A (i,j)) (B (i,j))
          then C (i,j) else 0) := by rw [if_pos hpcell]
      _ ≤ _ := Finset.single_le_sum (s := S)
        (f := fun ij : ℕ×ℕ =>
          if p∈GoldbachChowla.PrimeHarmonic.primeHarmonicBox N (A ij) (B ij)
          then C ij else 0)
        (fun ij hij => by
          split_ifs
          · exact hCn ij hij
          · exact le_rfl) hij
  have hbox := GoldbachChowla.PrimeHarmonic.primeLogHarmonicBox_majorant_volume_eventually_le
    (fun N => GoldbachChowla.PrimeHarmonic.primeHarmonicBox N
      (fun _ : Fin 2 => a) (fun _ => b))
    (fun N p => F (primeLogPoint N p)) S A B C hAn hAB hCn hdom (half_pos hε)
  have hmass : (∑ ij∈S, C ij*∏ k, (B ij k-A ij k)) ≤
      (∫ x in a..b, ∫ y in a..b, F (x,y))+2*η*(b-a)^2 := by
    have h := gridUpperMass_le_integral F hF hab hn hosc
    dsimp only [S]
    rw [Finset.product_eq_sprod,Finset.sum_product]
    simpa only [A,B,C,gridBoxLower,gridBoxUpper,
      Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,gridNode_step,mul_assoc] using h
  filter_upwards [hbox] with N hN
  change continuousPrimeLogSum F a b N ≤ _ at hN
  linarith

def continuousTightKernel (z : ℝ×ℝ) : ℝ :=
  16*clippedWeightedKernel tightLamR tightDenR ((8 : ℝ)/25) tightLamR
    ((8 : ℝ)/25) tightLamR z.1 z.2

theorem continuous_continuousTightKernel : Continuous continuousTightKernel := by
  have hc := continuous_clippedWeightedKernel (lam := tightLamR) (d := tightDenR)
    (u := (8 : ℝ)/25) (v := tightLamR) (r := (8 : ℝ)/25) (s := tightLamR)
    (by norm_num) (by norm_num)
    (by norm_num [tightLamR,tightCutoffQ]) (by norm_num [tightLamR,tightCutoffQ])
    (by norm_num [tightLamR,tightCutoffQ])
  exact continuous_const.mul hc

theorem continuousTightKernel_eq {x y : ℝ}
    (hx : x∈Set.Icc ((8 : ℝ)/25) tightLamR)
    (hy : y∈Set.Icc ((8 : ℝ)/25) tightLamR) :
    continuousTightKernel (x,y)=
      16*(hingeWeight tightLamR x*hingeWeight tightLamR y*kernel x y) := by
  unfold continuousTightKernel
  rw [clippedWeightedKernel_eq hx hy]
  unfold weightedKernel
  rw [actualAffine_eq_hinge hx.2,actualAffine_eq_hinge hy.2]

theorem continuousTightKernel_nonneg {x y : ℝ}
    (hx : x∈Set.Icc ((8 : ℝ)/25) tightLamR)
    (hy : y∈Set.Icc ((8 : ℝ)/25) tightLamR) :
    0≤continuousTightKernel (x,y) := by
  rw [continuousTightKernel_eq hx hy]
  have hx0 : 0<x := by linarith only [hx.1]
  have hy0 : 0<y := by linarith only [hy.1]
  have hk : 0≤kernel x y := by unfold kernel; positivity
  have hcutoff : (1 : ℝ)/3<tightLamR := by norm_num [tightLamR,tightCutoffQ]
  exact mul_nonneg (by norm_num) (mul_nonneg
    (mul_nonneg (hingeWeight_nonneg hcutoff) (hingeWeight_nonneg hcutoff)) hk)

theorem continuousTightKernel_double_integral :
    (∫ x in (8 : ℝ)/25..tightLamR, ∫ y in (8 : ℝ)/25..tightLamR,
      continuousTightKernel (x,y)) = globalHingeIntegral := by
  have hab : (8 : ℝ)/25≤tightLamR := by norm_num [tightLamR,tightCutoffQ]
  unfold globalHingeIntegral
  calc
    _ = ∫ x in (8 : ℝ)/25..tightLamR, ∫ y in (8 : ℝ)/25..tightLamR,
        16*(hingeWeight tightLamR x*hingeWeight tightLamR y*kernel x y) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      apply intervalIntegral.integral_congr
      intro y hy
      rw [Set.uIcc_of_le hab] at hy
      exact continuousTightKernel_eq hx hy
    _ = _ := by simp only [intervalIntegral.integral_const_mul]

def actualTightKernel (z : ℝ×ℝ) : ℝ :=
  16*(hingeWeight tightLamR z.1*hingeWeight tightLamR z.2*kernel z.1 z.2)

def primeWeightedKernelSum (N : ℕ) : ℝ :=
  continuousPrimeLogSum actualTightKernel ((8 : ℝ)/25) tightLamR N

theorem continuousPrimeLogSum_eq_primeWeightedKernelSum {N : ℕ} (hN : (1 : ℝ)<N) :
    continuousPrimeLogSum continuousTightKernel ((8 : ℝ)/25) tightLamR N =
      primeWeightedKernelSum N := by
  unfold primeWeightedKernelSum continuousPrimeLogSum
  apply Finset.sum_congr rfl
  intro p hp
  have h := (GoldbachChowla.PrimeHarmonic.mem_primeHarmonicBox_iff hN).1 hp
  have hx : (primeLogPoint N p).1∈Set.Icc ((8 : ℝ)/25) tightLamR :=
    ⟨(h 0).2.1.le,(h 0).2.2⟩
  have hy : (primeLogPoint N p).2∈Set.Icc ((8 : ℝ)/25) tightLamR :=
    ⟨(h 1).2.1.le,(h 1).2.2⟩
  rw [show continuousTightKernel (primeLogPoint N p)=actualTightKernel (primeLogPoint N p)
    from continuousTightKernel_eq hx hy]

/-- The actual positive-part weighted prime tuple sum is controlled by the
actual hinge integral, with no quadrature or desired-limit premise. -/
theorem primeWeightedKernelSum_eventually_le {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, primeWeightedKernelSum N≤globalHingeIntegral+ε := by
  have h := continuousPrimeLogSum_eventually_le continuousTightKernel
    continuous_continuousTightKernel (a := (8 : ℝ)/25) (b := tightLamR)
    (by norm_num) (by norm_num [tightLamR,tightCutoffQ])
    (fun x hx y hy => continuousTightKernel_nonneg hx hy) hε
  filter_upwards [h,eventually_ge_atTop (2 : ℕ)] with N hN hN2
  have hN1 : (1 : ℝ)<N := by exact_mod_cast hN2
  rwa [continuousPrimeLogSum_eq_primeWeightedKernelSum hN1,
    continuousTightKernel_double_integral] at hN

theorem primeWeightedKernelSum_eventually_nonneg :
    ∀ᶠ N : ℕ in atTop, 0≤primeWeightedKernelSum N := by
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hN1 : (1 : ℝ)<N := by exact_mod_cast hN
  rw [← continuousPrimeLogSum_eq_primeWeightedKernelSum hN1]
  unfold continuousPrimeLogSum
  apply Finset.sum_nonneg
  intro p hp
  have h := (GoldbachChowla.PrimeHarmonic.mem_primeHarmonicBox_iff hN1).1 hp
  have hx : (primeLogPoint N p).1∈Set.Icc ((8 : ℝ)/25) tightLamR :=
    ⟨(h 0).2.1.le,(h 0).2.2⟩
  have hy : (primeLogPoint N p).2∈Set.Icc ((8 : ℝ)/25) tightLamR :=
    ⟨(h 1).2.1.le,(h 1).2.2⟩
  apply mul_nonneg (continuousTightKernel_nonneg hx hy)
  apply Finset.prod_nonneg
  intro i hi
  exact div_nonneg (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    (Real.log_pos hN1).le

theorem primeWeightedKernelSum_limsup_le :
    Filter.limsup primeWeightedKernelSum atTop≤globalHingeIntegral := by
  apply le_of_forall_pos_le_add
  intro ε hε
  exact Filter.limsup_le_of_le
    (isCoboundedUnder_le_of_eventually_le atTop primeWeightedKernelSum_eventually_nonneg)
    (primeWeightedKernelSum_eventually_le hε)

theorem primeWeightedKernelSum_eventually_lt_displayed :
    ∀ᶠ N : ℕ in atTop, primeWeightedKernelSum N<(998957933 : ℝ)/10^10 := by
  have hgap : 0<(998957933 : ℝ)/10^10-globalHingeIntegral :=
    sub_pos.mpr globalHingeIntegral_lt_displayed
  have h := primeWeightedKernelSum_eventually_le (half_pos hgap)
  filter_upwards [h] with N hN
  linarith

#print axioms continuousPrimeLogSum_eventually_le
#print axioms continuousTightKernel_double_integral
#print axioms primeWeightedKernelSum_eventually_le
#print axioms primeWeightedKernelSum_limsup_le
#print axioms primeWeightedKernelSum_eventually_lt_displayed

end GoldbachChowla.PublicSupplement.Fractional
