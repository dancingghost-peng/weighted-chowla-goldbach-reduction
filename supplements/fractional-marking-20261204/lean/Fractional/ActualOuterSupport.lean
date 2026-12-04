import Fractional.ActualFiberSupport
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The physical lower endpoint is alpha+O(1/log N), rather than alpha
pointwise. Every fixed smaller endpoint is eventually valid uniformly
over all actual marked fibers of the same target. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace GoldbachChowla.PublicSupplement.Fractional

theorem roughPrime_coordinate_interior_lower {s : Shell} {N n p : ℕ}
    (hN : 1<N) (hn : roughTriple n) (hp : p∈n.primeFactors)
    (hlow : interiorEta s*(N : ℝ)≤n) :
    (8 : ℝ)/25+((8 : ℝ)/25)*Real.log (interiorEta s)/Real.log N≤
      Real.log p/Real.log N := by
  have hη := interiorEta_pos s
  have hNp : (0 : ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hL : 0<Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hlog := Real.log_le_log (mul_pos hη hNp) hlow
  rw [Real.log_mul hη.ne' hNp.ne'] at hlog
  have hh := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ)≤8/25)) hL.le
  have heq : ((8 : ℝ)/25)*(Real.log (interiorEta s)+Real.log N)/Real.log N=
      (8 : ℝ)/25+((8 : ℝ)/25)*Real.log (interiorEta s)/Real.log N := by
    field_simp
    ring
  rw [heq] at hh
  exact hh.trans (roughTriple_prime_log_lower hN hn hp)

theorem actualFiber_lower_coordinates_eventually (s : Shell) {a : ℝ}
    (ha : a<(8 : ℝ)/25) :
    ∀ᶠ N : ℕ in atTop, ∀ n p u : ℕ,n∈actualFiberSet s N p u →
      a<Real.log p/Real.log N ∧ a<Real.log u/Real.log N := by
  classical
  have hnlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun N : ℕ => ((8 : ℝ)/25)*Real.log (interiorEta s)/Real.log N)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hnlog
  have hlim : Tendsto (fun N : ℕ =>
      (8 : ℝ)/25+((8 : ℝ)/25)*Real.log (interiorEta s)/Real.log N)
      atTop (𝓝 ((8 : ℝ)/25)) := by
    simpa using tendsto_const_nhds.add hzero
  filter_upwards [eventually_ge_atTop (2 : ℕ),hlim.eventually (lt_mem_nhds ha)] with N hN hlow
  intro n p u hn
  obtain ⟨hnN,hbad,hpn,hum⟩ := Finset.mem_filter.mp hn
  have hη := badPair_interior_lower hbad (by omega)
  exact ⟨hlow.trans_le (roughPrime_coordinate_interior_lower (by omega) hbad.2.2.1 hpn hη.1),
    hlow.trans_le (roughPrime_coordinate_interior_lower (by omega) hbad.2.2.2 hum hη.2)⟩

theorem hingeWeight_eq_zero_of_cutoff {lam x : ℝ} (hx : lam≤x) :
    hingeWeight lam x=0 := by
  simp only [hingeWeight,max_eq_left (sub_nonpos.mpr hx),zero_div]

theorem hingeWeight_pos_implies_below {lam x : ℝ} (hw : 0<hingeWeight lam x) : x<lam := by
  by_contra hx
  have hz := hingeWeight_eq_zero_of_cutoff (le_of_not_gt hx)
  rw [hz] at hw
  exact (lt_irrefl 0) hw

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.actualFiber_lower_coordinates_eventually
