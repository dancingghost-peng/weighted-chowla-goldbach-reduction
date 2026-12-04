import Fractional.PrimeReciprocal
import Fractional.ActualOuterSupport

/-! Exact finite reindexing of the actual double-prime fibers into the
logarithmic prime tuple box. Support comes from the actual fibers themselves. -/
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open MeasureTheory Filter
open scoped Interval BigOperators Topology Classical

namespace GoldbachChowla.PublicSupplement.Fractional

theorem primeBox_coordinate_mem_outer {N : ℕ} {a lam : ℝ}
    (hN : 1<N) (hlam : lam≤1) {x : Fin 2→ℕ}
    (hx : x∈GoldbachChowla.PrimeHarmonic.primeHarmonicBox N
      (fun _ : Fin 2 => a) (fun _ => lam)) (k : Fin 2) :
    x k∈outerPrimes N := by
  have hN1 : (1 : ℝ)<N := by exact_mod_cast hN
  have h := (GoldbachChowla.PrimeHarmonic.mem_primeHarmonicBox_iff hN1).1 hx k
  have hNp : (0 : ℝ)<N := lt_trans (by norm_num) hN1
  have hxp : (0 : ℝ)<x k := by exact_mod_cast h.1.pos
  have hlog : Real.log (x k)≤Real.log N := by
    simpa only [one_mul] using
      (div_le_iff₀ (Real.log_pos hN1)).1 (h.2.2.trans hlam)
  have hcast : (x k : ℝ)≤N := (Real.log_le_log_iff hxp hNp).1 hlog
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨h.1.pos,by exact_mod_cast hcast⟩,h.1⟩

theorem sum_outerPrimes_eq_primeBox {N : ℕ} {a lam : ℝ}
    (hN : 1<N) (hlam : lam≤1) (T : ℕ→ℕ→ℝ)
    (hsupport : ∀ p∈outerPrimes N, ∀ u∈outerPrimes N, T p u≠0 →
      a<Real.log p/Real.log N ∧ Real.log p/Real.log N≤lam ∧
      a<Real.log u/Real.log N ∧ Real.log u/Real.log N≤lam) :
    (∑ p∈outerPrimes N,∑ u∈outerPrimes N,T p u)=
      ∑ x∈GoldbachChowla.PrimeHarmonic.primeHarmonicBox N
        (fun _ : Fin 2 => a) (fun _ => lam), T (x 0) (x 1) := by
  have hN1 : (1 : ℝ)<N := by exact_mod_cast hN
  rw [← Finset.sum_product' (outerPrimes N) (outerPrimes N) T]
  apply Finset.sum_bij_ne_zero (fun ij hij hT => ![ij.1,ij.2])
  · intro ij hij hT
    have hij' := Finset.mem_product.mp hij
    have hs := hsupport ij.1 hij'.1 ij.2 hij'.2 hT
    apply (GoldbachChowla.PrimeHarmonic.mem_primeHarmonicBox_iff hN1).2
    intro k
    fin_cases k
    · exact ⟨(Finset.mem_filter.mp hij'.1).2,hs.1,hs.2.1⟩
    · exact ⟨(Finset.mem_filter.mp hij'.2).2,hs.2.2.1,hs.2.2.2⟩
  · intro ij₁ hij₁ hT₁ ij₂ hij₂ hT₂ heq
    have h0 := congrArg (fun x : Fin 2→ℕ => x 0) heq
    have h1 := congrArg (fun x : Fin 2→ℕ => x 1) heq
    exact Prod.ext h0 h1
  · intro x hx hxT
    refine ⟨(x 0,x 1),Finset.mem_product.mpr
      ⟨primeBox_coordinate_mem_outer hN hlam hx 0,
        primeBox_coordinate_mem_outer hN hlam hx 1⟩,hxT,?_⟩
    funext k
    fin_cases k <;> rfl
  · intro ij hij hT
    rfl

theorem actualFiberCount_ne_zero_has_member {s : Shell} {N p u : ℕ}
    (hc : actualFiberCount s N p u≠0) : (actualFiberSet s N p u).Nonempty := by
  have hcard : (actualFiberSet s N p u).card≠0 := by
    intro hz
    apply hc
    rw [actualFiberCount_eq_card,hz]
    norm_num
  exact Finset.card_pos.mp (Nat.pos_of_ne_zero hcard)

theorem actualWeightedFibers_eq_primeBox_eventually (s : Shell) {a lam : ℝ}
    (ha : a<(8 : ℝ)/25) (hlam : (1 : ℝ)/3<lam) (hlam1 : lam≤1) :
    ∀ᶠ N : ℕ in atTop, actualWeightedFibers s N lam=
      ∑ x∈GoldbachChowla.PrimeHarmonic.primeHarmonicBox N
        (fun _ : Fin 2 => a) (fun _ => lam),
        hingeWeight lam (primeLogPoint N x).1*hingeWeight lam (primeLogPoint N x).2*
          actualFiberCount s N (x 0) (x 1) := by
  filter_upwards [actualFiber_lower_coordinates_eventually s ha,
    eventually_ge_atTop (2 : ℕ)] with N hlow hN
  unfold actualWeightedFibers
  apply sum_outerPrimes_eq_primeBox (by omega) hlam1
  intro p hp u hu hT
  have hmul := mul_ne_zero_iff.mp hT
  have hw := mul_ne_zero_iff.mp hmul.1
  obtain ⟨n,hn⟩ := actualFiberCount_ne_zero_has_member hmul.2
  have hlower := hlow n p u hn
  have hwp : 0<hingeWeight lam (Real.log p/Real.log N) :=
    lt_of_le_of_ne (hingeWeight_nonneg hlam) (Ne.symm hw.1)
  have hwu : 0<hingeWeight lam (Real.log u/Real.log N) :=
    lt_of_le_of_ne (hingeWeight_nonneg hlam) (Ne.symm hw.2)
  exact ⟨hlower.1,(hingeWeight_pos_implies_below hwp).le,
    hlower.2,(hingeWeight_pos_implies_below hwu).le⟩

#print axioms sum_outerPrimes_eq_primeBox
#print axioms actualWeightedFibers_eq_primeBox_eventually

end GoldbachChowla.PublicSupplement.Fractional
