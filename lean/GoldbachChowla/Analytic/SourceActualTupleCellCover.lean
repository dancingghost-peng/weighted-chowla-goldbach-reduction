import GoldbachChowla.Analytic.SourceActualTupleSum
import GoldbachChowla.Analytic.SourcePrimeCellPadding
import GoldbachChowla.Certificate.SelectedArithmeticLeaves

/-! A finite bridge from the literal integer-loss carrier to actual
prime-tuple cell masses. The leaf cover is the only input: the prime
axes, shell conditions, and integer-to-tuple reconstruction are proved
for the actual carrier. No distribution or mass hypothesis is used. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

theorem unprojectedCompositePrimeTuple_free_mem {r : ℕ} (s : Shell) (N : ℕ)
    (v : Fin (r + 1) → ℕ)
    (hv : (⟨r + 1, v⟩ : Σ k : ℕ, Fin k → ℕ) ∈ unprojectedCompositePrimeTuples s N) :
    (fun i : Fin r => v i.castSucc) ∈
      Fintype.piFinset (fun _ : Fin r => PrimeHarmonic.primesUpTo N) := by
  apply Fintype.mem_piFinset.mpr
  intro i
  exact PrimeHarmonic.mem_primesUpTo.mpr
    ⟨unprojectedCompositePrimeTuples_prime s N _ hv i.castSucc,
      unprojectedCompositePrimeTuples_factor_le_target s N _ hv i.castSucc⟩

theorem unprojectedCompositePrimeTuple_last_mem {r : ℕ} (s : Shell) (N : ℕ)
    (v : Fin (r + 1) → ℕ)
    (hv : (⟨r + 1, v⟩ : Σ k : ℕ, Fin k → ℕ) ∈ unprojectedCompositePrimeTuples s N) :
    v (Fin.last r) ∈ sourcePrimeLastAxis s N (fun i : Fin r => v i.castSucc) := by
  have hp := unprojectedCompositePrimeTuples_prime s N _ hv
  have hL := (Finset.mem_filter.mp
    (unprojectedCompositePrimeTuples_product_mem s N _ hv)).2
  have hJ := (unprojectedCompositeLoss_nonzero_support s N _ hL).1.1
  apply (mem_sourcePrimeLastAxis_iff s N _
    (sourceFreePrimeProduct_pos _ (fun i => hp i.castSucc)) _).mpr
  refine ⟨hp (Fin.last r), ?_⟩
  simpa only [sourcePrimeTuple_split_product, sourcePrimeSigmaProduct] using hJ

private def sourceSplitTupleJoin (z : Σ r : ℕ, Σ x : Fin r → ℕ, ℕ) :
    Σ k : ℕ, Fin k → ℕ := ⟨z.1 + 1, Fin.snoc z.2.1 z.2.2⟩

set_option maxHeartbeats 800000 in
theorem unprojectedCompositeLoss_sum_le_cell_cover (s : Shell) (N : ℕ)
    (L : ℕ → Finset Certificate.ArithmeticLeaf)
    (hcover : ∀ r ∈ Finset.Icc 2 6, ∀ v : Fin (r + 1) → ℕ,
      (⟨r + 1, v⟩ : Σ k : ℕ, Fin k → ℕ) ∈ unprojectedCompositePrimeTuples s N →
      ∃ a ∈ L r, sourcePrimeTupleCoordinates (fun i : Fin r => v i.castSucc)
        (v (Fin.last r)) ∈ Certificate.halfOpenProjectionCell a.mesh r a.index) :
    (∑ n ∈ Finset.Icc 1 N, Real.log n * unprojectedCompositeLoss s N n) ≤
      ∑ r ∈ Finset.Icc 2 6, ∑ a ∈ L r,
        sourcePrimeCellMass s N a.mesh r a.index := by
  let A := unprojectedCompositePrimeTuples s N
  let X := fun r => Fintype.piFinset (fun _ : Fin r => PrimeHarmonic.primesUpTo N)
  let U : Finset (Σ r : ℕ, Σ x : Fin r → ℕ, ℕ) :=
    (Finset.Icc 2 6).sigma (fun r => (X r).sigma (sourcePrimeLastAxis s N))
  let f := fun t : Σ k : ℕ, Fin k → ℕ => Real.log (sourcePrimeSigmaProduct t) *
    unprojectedCompositeLoss s N (sourcePrimeSigmaProduct t)
  let g := fun z : Σ r : ℕ, Σ x : Fin r → ℕ, ℕ =>
    ∑ a ∈ L z.1, if sourcePrimeTupleCoordinates z.2.1 z.2.2 ∈
      Certificate.halfOpenProjectionCell a.mesh z.1 a.index
      then sourcePrimeTupleLoss z.2.1 z.2.2 else 0
  have hg : ∀ z, 0 ≤ g z := by
    intro z
    apply Finset.sum_nonneg
    intro a ha
    split_ifs
    · exact sourcePrimeTupleLoss_nonneg _ _
    · exact le_rfl
  have hspl : ∀ t : {t // t ∈ A}, ∃ r ∈ Finset.Icc 2 6,
      ∃ x : Fin r → ℕ, ∃ q : ℕ, t.val = ⟨r + 1, Fin.snoc x q⟩ := by
    intro t
    exact unprojectedCompositePrimeTuples_split s N t.val t.property
  choose r hr x q heq using hspl
  let e := fun t : {t // t ∈ A} => (⟨r t, ⟨x t, q t⟩⟩ : Σ r : ℕ, Σ x : Fin r → ℕ, ℕ)
  have hjoin : ∀ t, t.val = sourceSplitTupleJoin (e t) := heq
  have he : Function.Injective e := by
    intro t u h
    apply Subtype.ext
    rw [hjoin t, hjoin u, h]
  have hemem : ∀ t, e t ∈ U := by
    intro t
    have hv : (⟨r t + 1, Fin.snoc (x t) (q t)⟩ : Σ k : ℕ, Fin k → ℕ) ∈
        unprojectedCompositePrimeTuples s N := by
      rw [← heq t]
      exact t.property
    apply Finset.mem_sigma.mpr
    refine ⟨hr t, Finset.mem_sigma.mpr ⟨?_, ?_⟩⟩
    · simpa only [Fin.snoc_castSucc] using
        unprojectedCompositePrimeTuple_free_mem s N _ hv
    · simpa only [Fin.snoc_castSucc, Fin.snoc_last] using
        unprojectedCompositePrimeTuple_last_mem s N _ hv
  have hterm : ∀ t, f t.val ≤ g (e t) := by
    intro t
    have hv : (⟨r t + 1, Fin.snoc (x t) (q t)⟩ : Σ k : ℕ, Fin k → ℕ) ∈
        unprojectedCompositePrimeTuples s N := by
      rw [← heq t]
      exact t.property
    obtain ⟨a, ha, hcell⟩ := hcover (r t) (hr t) _ hv
    have hcell' : sourcePrimeTupleCoordinates (x t) (q t) ∈
        Certificate.halfOpenProjectionCell a.mesh (r t) a.index := by
      simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hcell
    have hloss : f t.val = sourcePrimeTupleLoss (x t) (q t) := by
      dsimp only [f]
      rw [heq t]
      simpa only [sourcePrimeSigmaProduct, Fin.snoc_castSucc, Fin.snoc_last] using
        unprojectedCompositePrimeTuple_loss_eq s N _ hv
    rw [hloss]
    have hsingle := Finset.single_le_sum (s := L (r t))
      (f := fun a => if sourcePrimeTupleCoordinates (x t) (q t) ∈
        Certificate.halfOpenProjectionCell a.mesh (r t) a.index
        then sourcePrimeTupleLoss (x t) (q t) else 0)
      (fun a ha => by
        split_ifs
        · exact sourcePrimeTupleLoss_nonneg _ _
        · exact le_rfl) ha
    simpa only [g, e, if_pos hcell'] using hsingle
  calc
    _ = ∑ t ∈ A.attach, f t.val := by
      rw [Finset.sum_attach]
      exact unprojectedCompositeLoss_sum_eq_primeTuples s N
    _ ≤ ∑ z ∈ U, g z := Finset.sum_le_sum_of_injOn e he.injOn
      (by intro z hz; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz; exact hemem t)
      (fun t ht => hterm t) (fun z hz hnot => hg z)
    _ = _ := by
      dsimp only [U]
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.sum_sigma]
      dsimp only [g]
      calc
        _ = ∑ x ∈ X r, ∑ a ∈ L r, ∑ q ∈ sourcePrimeLastAxis s N x,
            if sourcePrimeTupleCoordinates x q ∈
              Certificate.halfOpenProjectionCell a.mesh r a.index
            then sourcePrimeTupleLoss x q else 0 := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [Finset.sum_comm]
        _ = _ := by
          rw [Finset.sum_comm]
          rfl

end GoldbachChowla
