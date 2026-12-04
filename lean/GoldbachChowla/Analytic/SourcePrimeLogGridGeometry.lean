import GoldbachChowla.Analytic.SourcePrimeLogGrid
import GoldbachChowla.Analytic.SourceSubsetFaceEnvelope

/-! The moving prime grid as actual real logarithmic boxes and actual
coarse integer rectangles.  A box containing one tuple of product at most
the target has upper-corner product at most twice the target once its
total logarithmic width is at most `log 2`. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

def sourcePrimeLogGridLogBox {k : ℕ} (δ : ℝ) (t : Fin k → ℕ) : SourceLogBox k where
  lower := fun i => sourcePrimeLogGridLower δ (t i)
  upper := fun i => sourcePrimeLogGridUpper δ (t i)

theorem sourcePrimeLogGridLogBox_width {k : ℕ} (δ : ℝ) (t : Fin k → ℕ) :
    (sourcePrimeLogGridLogBox δ t).WidthLe δ := by
  intro i
  exact (sourcePrimeLogGrid_width δ (t i)).le

theorem sourcePrimeLogGridLogBox_contains {k : ℕ} (δ : ℝ) (t p : Fin k → ℕ)
    (hp : ∀ i, p i ∈ sourcePrimeLogGridAxis δ (t i)) :
    (sourcePrimeLogGridLogBox δ t).Contains (fun i => Real.log (p i : ℝ)) := by
  intro i
  have h := (mem_sourcePrimeLogGridAxis_iff_log δ (t i) (p i)
    (sourcePrimeLogGridAxis_mem_pos δ (t i) (p i) (hp i))).mp (hp i)
  exact ⟨h.1, h.2.le⟩

def sourcePrimeLogGridGroupedUpper {r : ℕ} (δ : ℝ) (t : Fin (r+1) → ℕ) : ℕ :=
  ∏ i : Fin r, sourcePrimeLogGridUpperNat δ (t i.castSucc)

def sourcePrimeLogGridLastUpper {r : ℕ} (δ : ℝ) (t : Fin (r+1) → ℕ) : ℕ :=
  sourcePrimeLogGridUpperNat δ (t (Fin.last r))

theorem sourcePrimeLogGridGroupedUpper_mul_last {r : ℕ}
    (δ : ℝ) (t : Fin (r+1) → ℕ) :
    sourcePrimeLogGridGroupedUpper δ t * sourcePrimeLogGridLastUpper δ t =
      ∏ i, sourcePrimeLogGridUpperNat δ (t i) :=
  (Fin.prod_univ_castSucc (fun i => sourcePrimeLogGridUpperNat δ (t i))).symm

theorem sourcePrimeLogGrid_grouped_mem_window {r : ℕ}
    (δ : ℝ) (t p : Fin (r+1) → ℕ)
    (hp : ∀ i, p i ∈ sourcePrimeLogGridAxis δ (t i)) :
    (∏ i : Fin r, p i.castSucc) ∈ Finset.Icc 1 (sourcePrimeLogGridGroupedUpper δ t) := by
  apply Finset.mem_Icc.mpr
  refine ⟨?_, ?_⟩
  · have hpos : 0 < ∏ i : Fin r, p i.castSucc :=
      Finset.prod_pos (s := Finset.univ) (f := fun i : Fin r => p i.castSucc)
        (fun (i : Fin r) hi => sourcePrimeLogGridAxis_mem_pos δ (t i.castSucc)
          (p i.castSucc) (hp i.castSucc))
    exact hpos
  · change (∏ i : Fin r, p i.castSucc) ≤
      ∏ i : Fin r, sourcePrimeLogGridUpperNat δ (t i.castSucc)
    exact Finset.prod_le_prod (fun (i : Fin r) hi => (Finset.mem_Ioc.mp (hp i.castSucc)).2)

theorem sourcePrimeLogGrid_last_mem_window {r : ℕ}
    (δ : ℝ) (t p : Fin (r+1) → ℕ)
    (hp : ∀ i, p i ∈ sourcePrimeLogGridAxis δ (t i)) :
    p (Fin.last r) ∈ Finset.Icc 1 (sourcePrimeLogGridLastUpper δ t) := by
  exact Finset.mem_Icc.mpr
    ⟨sourcePrimeLogGridAxis_mem_pos δ _ _ (hp (Fin.last r)),
      (Finset.mem_Ioc.mp (hp (Fin.last r))).2⟩

theorem sourcePrimeLogGrid_active_rectangle_product_le {r : ℕ}
    (δ : ℝ) (t p : Fin (r+1) → ℕ) (N : ℕ)
    (hp : ∀ i, p i ∈ sourcePrimeLogGridAxis δ (t i))
    (hprod : (∏ i, p i) ≤ N) (hδ : ((r+1 : ℕ) : ℝ) * δ ≤ Real.log 2) :
    sourcePrimeLogGridGroupedUpper δ t * sourcePrimeLogGridLastUpper δ t ≤ 2*N := by
  have hgeometry := sourcePrimeLogGrid_product_upper_le δ t p hp
  have hexp : Real.exp (((r+1 : ℕ) : ℝ) * δ) ≤ 2 := by
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_le_exp.mpr hδ
  have hpN : ((∏ i, p i : ℕ) : ℝ) ≤ N := by exact_mod_cast hprod
  have hbound : ((∏ i, sourcePrimeLogGridUpperNat δ (t i) : ℕ) : ℝ) ≤ 2 * (N : ℝ) :=
    hgeometry.trans (mul_le_mul hexp hpN (Nat.cast_nonneg _) (by norm_num))
  rw [← sourcePrimeLogGridGroupedUpper_mul_last δ t] at hbound
  exact_mod_cast hbound

end GoldbachChowla
