import GoldbachChowla.Analytic.SourcePrimeCellAsymptotics

/-! One-sided movement from the actual log(product) cell to a fixed
log(target) prime box. The actual shell lies below the target, so only
lower endpoints need padding. The final theorem bounds a literal
unrestricted positive prime-tuple cell mass by its certificate charge.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Topology

namespace GoldbachChowla

open Filter Finset Real

theorem sourceShell_log_ratio_bounds_eventually (s : Shell) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, shellMem s N n →
      0 < Real.log n ∧ 1-δ < Real.log n/Real.log N ∧ Real.log n/Real.log N ≤ 1 := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_gt_atTop (-Real.log s.left/δ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2/s.left),
    eventually_ge_atTop (2 : ℕ)] with N hlarge hsize hN
  intro n hn
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hLn : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hleft2 : (2 : ℝ) ≤ s.left*N := by
    simpa only [mul_comm] using (div_le_iff₀ s.left_pos).mp hsize
  have hnp : (0 : ℝ) < n := by linarith [hn.1]
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith [hn.1])
  have hloglo : Real.log s.left+Real.log N ≤ Real.log n := by
    have hh := Real.log_le_log (mul_pos s.left_pos hNp) hn.1.le
    rwa [Real.log_mul s.left_pos.ne' hNp.ne'] at hh
  have hdelta : -Real.log s.left < δ*Real.log N := by
    simpa only [mul_comm] using (div_lt_iff₀ hδ).mp hlarge
  have hnN : n < N := shellMem_lt_target s (by omega) hn
  have hloghi : Real.log (n : ℝ) ≤ Real.log N :=
    Real.log_le_log hnp (by exact_mod_cast hnN.le)
  refine ⟨hln, (lt_div_iff₀ hLn).mpr ?_, (div_le_iff₀ hLn).mpr ?_⟩
  · nlinarith only [hdelta, hloglo]
  · simpa using hloghi

theorem sourcePrimeTuple_cell_mem_paddedBox_eventually
    (s : Shell) (m r : ℕ) (t : List ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hb : (∑ i, sourceCellUpper m r t i) ≤ (15/16 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ x : Fin r → ℕ, ∀ q : ℕ,
      (∀ i, (x i).Prime) → shellMem s N (sourcePrimeTupleProduct x q) →
      sourcePrimeTupleCoordinates x q ∈ Certificate.halfOpenProjectionCell m r t →
      x ∈ PrimeHarmonic.primeHarmonicBox N (sourceCellLower m r t δ) (sourceCellUpper m r t) := by
  filter_upwards [sourceShell_log_ratio_bounds_eventually s δ hδ,
    eventually_ge_atTop (2 : ℕ)] with N hratio hN
  intro x q hx hJ hcell
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hLn : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  obtain ⟨hln, hlo, hhi⟩ := hratio (sourcePrimeTupleProduct x q) hJ
  have hcoords : ∀ i : Fin r,
      (t.getD i 0 : ℝ)/m ≤ sourcePrimeTupleCoordinates x q i ∧
      sourcePrimeTupleCoordinates x q i < sourceCellUpper m r t i := by
    simpa only [Certificate.halfOpenProjectionCell, Set.mem_univ_pi, Set.mem_Ico,
      sourceCellUpper] using hcell
  apply (PrimeHarmonic.mem_primeHarmonicBox_iff hN1).mpr
  intro i
  have hbi : sourceCellUpper m r t i ≤ 1 := by
    have hh : sourceCellUpper m r t i ≤ ∑ j, sourceCellUpper m r t j :=
      Finset.single_le_sum (fun j hj => by unfold sourceCellUpper; positivity) (Finset.mem_univ i)
    exact hh.trans (hb.trans (by norm_num))
  have hui : 0 < sourcePrimeTupleCoordinates x q i :=
    div_pos (Real.log_pos (by exact_mod_cast (hx i).one_lt)) hln
  have hui1 : sourcePrimeTupleCoordinates x q i ≤ 1 := (hcoords i).2.le.trans hbi
  have heq : Real.log (x i)/Real.log N = sourcePrimeTupleCoordinates x q i*
      (Real.log (sourcePrimeTupleProduct x q)/Real.log N) := by
    unfold sourcePrimeTupleCoordinates
    field_simp [hln.ne', hLn.ne']
  have hmove := mul_lt_mul_of_pos_left hlo hui
  have hupper := mul_le_mul_of_nonneg_left hhi hui.le
  have hdeltau := mul_le_mul_of_nonneg_left hui1 hδ.le
  refine ⟨hx i, ?_, ?_⟩
  · rw [heq]
    unfold sourceCellLower
    nlinarith only [hmove, hdeltau, (hcoords i).1]
  · rw [heq]
    have hu : sourcePrimeTupleCoordinates x q i*
        (Real.log (sourcePrimeTupleProduct x q)/Real.log N) ≤ sourcePrimeTupleCoordinates x q i := by
      simpa only [mul_one] using hupper
    exact hu.trans ((hcoords i).2.le)

def sourcePrimeCellMass (s : Shell) (N m r : ℕ) (t : List ℕ) : ℝ :=
  ∑ x ∈ Fintype.piFinset (fun _ : Fin r => PrimeHarmonic.primesUpTo N),
    ∑ q ∈ sourcePrimeLastAxis s N x,
      if sourcePrimeTupleCoordinates x q ∈ Certificate.halfOpenProjectionCell m r t
      then sourcePrimeTupleLoss x q else 0

theorem sourcePrimeCellMass_nonneg (s : Shell) (N m r : ℕ) (t : List ℕ) :
    0 ≤ sourcePrimeCellMass s N m r t := by
  unfold sourcePrimeCellMass
  apply Finset.sum_nonneg
  intro x hx
  apply Finset.sum_nonneg
  intro q hq
  split_ifs
  · exact sourcePrimeTupleLoss_nonneg x q
  · exact le_rfl

theorem sourcePrimeCellMass_le_padded_eventually
    (s : Shell) (m r : ℕ) (t : List ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hb : (∑ i, sourceCellUpper m r t i) ≤ (15/16 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, sourcePrimeCellMass s N m r t ≤
      sourcePrimeCellBoxMass s N m r t δ := by
  filter_upwards [sourcePrimeTuple_cell_mem_paddedBox_eventually s m r t δ hδ hb]
    with N hcover
  let A := Fintype.piFinset (fun _ : Fin r => PrimeHarmonic.primesUpTo N)
  let B := PrimeHarmonic.primeHarmonicBox N (sourceCellLower m r t δ) (sourceCellUpper m r t)
  let f : (Fin r → ℕ) → ℝ := fun x => ∑ q ∈ sourcePrimeLastAxis s N x,
    if sourcePrimeTupleCoordinates x q ∈ Certificate.halfOpenProjectionCell m r t
    then sourcePrimeTupleLoss x q else 0
  have hf : ∀ x, 0 ≤ f x := by
    intro x
    apply Finset.sum_nonneg
    intro q hq
    split_ifs
    · exact sourcePrimeTupleLoss_nonneg x q
    · exact le_rfl
  have hzero : ∀ x ∈ A, x ∉ B → f x = 0 := by
    intro x hx hnot
    have hprime : ∀ i, (x i).Prime := fun i =>
      (PrimeHarmonic.mem_primesUpTo.mp (Fintype.mem_piFinset.mp hx i)).1
    apply Finset.sum_eq_zero
    intro q hq
    apply if_neg
    intro hcell
    have hJ := ((mem_sourcePrimeLastAxis_iff s N x (sourceFreePrimeProduct_pos x hprime) q).mp hq).2
    exact hnot (hcover x q hprime hJ hcell)
  change (∑ x ∈ A, f x) ≤ ∑ x ∈ B, f x
  calc
    _ = ∑ x ∈ A.filter (fun x => x ∈ B), f x := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hxb : x ∈ B
      · rw [if_pos hxb]
      · rw [if_neg hxb, hzero x hx hxb]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => (Finset.mem_filter.mp hx).2) (fun x hx hnot => hf x)

theorem sourcePrimeCellMass_padded_eventually_le
    (s : Shell) (m r : ℕ) (t : List ℕ) (δ : ℝ)
    (hm : 8 ≤ m) (ht : t.length = r) (hbudget : t.sum+t.getLastD 0 < m)
    (hδ : 0 < δ) (ha : ∀ i, 0 < sourceCellLower m r t δ i)
    (hb : (∑ i, sourceCellUpper m r t i) ≤ (15/16 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, sourcePrimeCellMass s N m r t ≤
      ((Certificate.cellCharge m t : ℝ)/Certificate.scale*(1+(m : ℝ)*δ)^r+ε)*
        shellLength s N := by
  filter_upwards [sourcePrimeCellMass_le_padded_eventually s m r t δ hδ hb,
    sourcePrimeCellBoxMass_eventually_le s m r t δ hm ht hbudget hδ ha hb hε]
    with N hcover hbound
  exact hcover.trans hbound

/-- A literal actual prime-tuple cell mass has the original certificate
charge as an eventual upper bound, with any positive error.  Padding is
chosen and removed inside the proof. -/
theorem sourcePrimeCellMass_certificate_eventually_le
    (s : Shell) (m r : ℕ) (t : List ℕ)
    (hm : 8 ≤ m) (ht : t.length = r) (hbudget : t.sum+t.getLastD 0 < m)
    (ha : ∀ i : Fin r, 0 < (t.getD i 0 : ℝ)/m)
    (hb : (∑ i, sourceCellUpper m r t i) ≤ (15/16 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, sourcePrimeCellMass s N m r t ≤
      ((Certificate.cellCharge m t : ℝ)/Certificate.scale+ε)*shellLength s N := by
  let C := (Certificate.cellCharge m t : ℝ)/Certificate.scale
  let g : ℝ → ℝ := fun δ => C*(1+(m : ℝ)*δ)^r
  have hg : ContinuousAt g 0 := by dsimp [g]; fun_prop
  have hg0 : g 0 = C := by simp only [g, mul_zero, add_zero, one_pow, mul_one]
  have hnear : ∀ᶠ δ : ℝ in 𝓝 0, g δ < C+ε/2 :=
    hg.tendsto.eventually (gt_mem_nhds (by rw [hg0]; linarith))
  have hapos : ∀ᶠ δ : ℝ in 𝓝 0, ∀ i : Fin r, 0 < sourceCellLower m r t δ i := by
    apply Filter.eventually_all.mpr
    intro i
    have hi : ContinuousAt (fun δ : ℝ => sourceCellLower m r t δ i) 0 := by
      unfold sourceCellLower
      fun_prop
    exact hi.tendsto.eventually (lt_mem_nhds (by simpa only [sourceCellLower, sub_zero] using ha i))
  have hboth : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      0 < δ ∧ (∀ i : Fin r, 0 < sourceCellLower m r t δ i) ∧ g δ < C+ε/2 := by
    filter_upwards [self_mem_nhdsWithin, hapos.filter_mono nhdsWithin_le_nhds,
      hnear.filter_mono nhdsWithin_le_nhds] with δ hδ hap hgp
    exact ⟨hδ, hap, hgp⟩
  obtain ⟨δ, hδ, hδa, hδg⟩ := hboth.exists
  filter_upwards [sourcePrimeCellMass_padded_eventually_le s m r t δ hm ht hbudget
    hδ hδa hb (half_pos hε), eventually_ge_atTop (1 : ℕ)] with N hmass hN
  have hlen : 0 ≤ shellLength s N := (shellLength_pos s (by omega)).le
  have hcoeff : g δ+ε/2 ≤ C+ε := by linarith only [hδg]
  exact hmass.trans (mul_le_mul_of_nonneg_right hcoeff hlen)

end GoldbachChowla
