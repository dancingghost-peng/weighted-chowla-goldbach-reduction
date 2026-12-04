import GoldbachChowla.Analytic.SourcePrimeCellPadding
import GoldbachChowla.Analytic.SourceCertificateLeafGeometry
import GoldbachChowla.Analytic.SourceActualTupleSum
import GoldbachChowla.Certificate.SelectedArithmeticLeaves
import GoldbachChowla.Certificate.CellPartitionRefined

/-! Actual selected arithmetic leaves, positive-loss coverage, and their
finite eventual mass budget. This module uses the literal checker choices
and the actual canonical composite source tuples.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Topology

namespace GoldbachChowla

open Filter Finset Real
open Certificate

def sourceGoodArithmeticLeaf (r : ℕ) (a : ArithmeticLeaf) : Prop :=
  128 ≤ a.mesh ∧ 8 ∣ a.mesh ∧ a.index.length = r ∧ 0 < a.charge ∧
    ∀ i : Fin r, a.mesh/8 ≤ a.index.getD i 0

def sourceCertificateLeaves (m r : ℕ) (selected : Finset (List ℕ)) : Finset ArithmeticLeaf :=
  (selectedArithmeticCover m selected (enumerateParents (r+1) m)).toFinset.filter
    (sourceGoodArithmeticLeaf r)

theorem sourceArithmeticCover_mesh (m : ℕ) (selected : Finset (List ℕ))
    (parents : List (List ℕ)) (a : ArithmeticLeaf)
    (ha : a ∈ selectedArithmeticCover m selected parents) : a.mesh = m ∨ a.mesh = 2*m := by
  obtain ⟨t, ht, hat⟩ := List.mem_flatMap.mp ha
  unfold selectedArithmeticLeaves at hat
  split_ifs at hat
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hat
    exact Or.inr rfl
  · have heq : a = ⟨m,t⟩ := List.mem_singleton.mp hat
    subst a
    exact Or.inl rfl

theorem sourceArithmeticCover_length (m r : ℕ) (selected : Finset (List ℕ))
    (a : ArithmeticLeaf)
    (ha : a ∈ selectedArithmeticCover m selected (enumerateParents (r+1) m)) :
    a.index.length = r := by
  obtain ⟨t, ht, hat⟩ := List.mem_flatMap.mp ha
  apply selectedArithmeticLeaves_length m r selected t _ a hat
  simpa using enumerateParents_length (r+1) m t ht

theorem sourceCertificateLeaves_charge_sum_le (m r : ℕ) (selected : Finset (List ℕ)) :
    (∑ a ∈ sourceCertificateLeaves m r selected, a.charge) ≤ checkedTotal (r+1) m selected := by
  have hsub : sourceCertificateLeaves m r selected ⊆
      (selectedArithmeticCover m selected (enumerateParents (r+1) m)).toFinset :=
    Finset.filter_subset _ _
  calc
    _ ≤ ∑ a ∈ (selectedArithmeticCover m selected (enumerateParents (r+1) m)).toFinset,
        a.charge := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a ha hnot => Nat.zero_le _)
    _ ≤ ((selectedArithmeticCover m selected (enumerateParents (r+1) m)).map
        ArithmeticLeaf.charge).sum := sum_toFinset_le_map_sum_nat _ _
    _ = checkedTotal (r+1) m selected := selectedArithmeticCover_total m selected _

theorem sourceCertificateLeaves_real_cost_le (m r : ℕ) (selected : Finset (List ℕ)) :
    (∑ a ∈ sourceCertificateLeaves m r selected, (a.charge : ℝ)/scale) ≤
      (checkedTotal (r+1) m selected : ℝ)/scale := by
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg scale)
  exact_mod_cast sourceCertificateLeaves_charge_sum_le m r selected

/-- Every actual nonzero composite tuple reaches a fixed good leaf. The
positive-charge test follows from the already proved actual integrand
bound and nonzero actual loss; empty or degenerate leaves are never used. -/
theorem sourceCertificateLeaves_cover_actual {r : ℕ} (s : Shell) (N m : ℕ)
    (selected : Finset (List ℕ)) (hm : 128 ≤ m) (hdiv : 8 ∣ m)
    (v : Fin (r+1) → ℕ)
    (hv : (⟨r+1,v⟩ : Σ k : ℕ, Fin k → ℕ) ∈ unprojectedCompositePrimeTuples s N) :
    ∃ a ∈ sourceCertificateLeaves m r selected,
      sourcePrimeTupleCoordinates (fun i : Fin r => v i.castSucc) (v (Fin.last r)) ∈
        halfOpenProjectionCell a.mesh r a.index := by
  let x := sourcePrimeTupleCoordinates (fun i : Fin r => v i.castSucc) (v (Fin.last r))
  have hd : actualDensityDomain r x := unprojectedCompositePrimeTuple_domain s N v hv
  have hs : (projectionVector r x).Pairwise (· < ·) :=
    unprojectedCompositePrimeTuple_projection_strict s N v hv
  have hr : ∀ z ∈ projectionVector r x, (1/8 : ℝ) < z :=
    unprojectedCompositePrimeTuple_projection_gt_eighth s N v hv
  have hmpos : 0 < m := by omega
  have hparent := floorPrefix_enumerated_of_strict_projection m r hmpos x hd hs hr
  have hcell := mem_halfOpenProjectionCell_floorPrefix m hmpos r x
    (fun i => le_of_lt (projectionVector_positive_on_domain r x hd (x i)
      (by simp [projectionVector])))
  obtain ⟨a, ha, hxa⟩ := selectedArithmeticCover_covers_parent m r hmpos selected _
    (floorPrefix m (List.ofFn x)) hparent (by simp) x hcell
  have hmesh := sourceArithmeticCover_mesh m selected _ a ha
  have hmleaf : 128 ≤ a.mesh := by rcases hmesh with h | h <;> rw [h] <;> omega
  have hdivleaf : 8 ∣ a.mesh := by
    rcases hmesh with h | h
    · simpa only [h] using hdiv
    · rw [h]
      exact dvd_mul_of_dvd_right hdiv 2
  have hlength := sourceArithmeticCover_length m r selected a ha
  have hfloor := floorPrefix_eq_of_mem_halfOpenProjectionCell a.mesh (by omega) r
    a.index hlength x hxa
  have hbudget : a.index.sum+a.index.getLastD 0 < a.mesh := by
    rw [← hfloor]
    exact floorPrefix_strict_budget_of_strict_projection a.mesh r (by omega) x hd hs
  have hL := (Finset.mem_filter.mp (unprojectedCompositePrimeTuples_product_mem s N _ hv)).2
  change unprojectedCompositeLoss s N (∏ i, v i) ≠ 0 at hL
  have hn := unprojectedSource_nonzero_gt_one s N _
    (unprojectedCompositeLoss_nonzero_source s N _ hL)
  have hlog : Real.log ((∏ i, v i : ℕ) : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hn)).ne'
  have htuple : sourcePrimeTupleLoss (fun i : Fin r => v i.castSucc) (v (Fin.last r)) ≠ 0 := by
    rw [← unprojectedCompositePrimeTuple_loss_eq s N v hv]
    exact mul_ne_zero hlog hL
  have hphi : actualLossIntegrand r x ≠ 0 := by
    intro hz
    apply htuple
    unfold sourcePrimeTupleLoss
    change actualLossIntegrand r x * _ / _ = 0
    rw [hz, zero_mul, zero_div]
  have hcharge : 0 < cellCharge a.mesh a.index := by
    by_contra hc
    have hc0 : cellCharge a.mesh a.index = 0 := by omega
    have hp := actualLossIntegrand_le_cellCharge_on_cube a.mesh (by omega) r a.index
      hlength hbudget x hxa
    simp only [hc0, Nat.cast_zero, zero_div, zero_mul] at hp
    exact hphi (le_antisymm hp (actualLossIntegrand_nonneg_unconditional r x))
  have hlower : ∀ i : Fin r, a.mesh/8 ≤ a.index.getD i 0 :=
    sourceCell_nat_lower_of_rough_point a.mesh r a.index (by omega) hdivleaf x hxa
      (fun i => hr (x i) (by simp [projectionVector]))
  refine ⟨a, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha, ?_⟩, hxa⟩
  exact ⟨hmleaf, hdivleaf, hlength, hcharge, hlower⟩

/-- The actual finite selected leaf sum has its literal checkedTotal
budget. Every PNT, padding and cell estimate is supplied by a proved
actual theorem, rather than by an analytic input field. -/
theorem sourceCertificateLeaves_mass_eventually_le (s : Shell) (m r : ℕ)
    (selected : Finset (List ℕ)) (hr : r ∈ Finset.Icc 2 6)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (∑ a ∈ sourceCertificateLeaves m r selected,
        sourcePrimeCellMass s N a.mesh r a.index) ≤
      ((checkedTotal (r+1) m selected : ℝ)/scale+ε)*shellLength s N := by
  let F := sourceCertificateLeaves m r selected
  let η := ε/((F.card : ℝ)+1)
  have hcardpos : 0 < (F.card : ℝ)+1 := by positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hηeq : η*((F.card : ℝ)+1) = ε := by dsimp [η]; field_simp [hcardpos.ne']
  have hηcard : (F.card : ℝ)*η ≤ ε := by nlinarith only [hηeq, hη]
  have hall : ∀ᶠ N : ℕ in atTop, ∀ a ∈ F,
      sourcePrimeCellMass s N a.mesh r a.index ≤ ((a.charge : ℝ)/scale+η)*shellLength s N := by
    apply (Filter.eventually_all_finset F).mpr
    intro a ha
    obtain ⟨hmleaf, hdivleaf, hlen, hc, hlo⟩ := (Finset.mem_filter.mp ha).2
    have hgeo := sourceCell_positive_leaf_geometry a.mesh r a.index hmleaf
      (by have := (Finset.mem_Icc.mp hr).1; omega) (Finset.mem_Icc.mp hr).2
      hlen hdivleaf hlo hc
    exact sourcePrimeCellMass_certificate_eventually_le s a.mesh r a.index (by omega) hlen
      (cellCharge_pos_strict_budget a.mesh a.index hc) hgeo.1 hgeo.2 hη
  filter_upwards [hall, eventually_ge_atTop (1 : ℕ)] with N hN hNpos
  have hlen : 0 ≤ shellLength s N := (shellLength_pos s (by omega)).le
  calc
    _ ≤ ∑ a ∈ F, ((a.charge : ℝ)/scale+η)*shellLength s N :=
      Finset.sum_le_sum fun a ha => hN a ha
    _ = ((∑ a ∈ F, (a.charge : ℝ)/scale)+(F.card : ℝ)*η)*shellLength s N := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((checkedTotal (r+1) m selected : ℝ)/scale+ε)*shellLength s N :=
      mul_le_mul_of_nonneg_right
        (add_le_add (sourceCertificateLeaves_real_cost_le m r selected) hηcard) hlen

end GoldbachChowla
