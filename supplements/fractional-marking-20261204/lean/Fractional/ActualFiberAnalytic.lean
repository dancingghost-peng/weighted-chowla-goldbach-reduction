import Fractional.ActualSieveFiber
import Fractional.FiberAnalyticMain
import Fractional.SieveLevelRough

/-! Uniform asymptotic upper sieve for the literal prime-pair fibers.
The only hypotheses concern prime logarithmic coordinates; no count or
sieve estimate is assumed. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Topology Classical

namespace GoldbachChowla.PublicSupplement.Fractional

def actualFiberH (N p u : ℕ) : ℝ := (N : ℝ)/((p : ℝ)*u)

theorem actualFiberH_log_eq {N p u : ℕ} (hN : 1<N) (hp : 0<p) (hu : 0<u) :
    Real.log (actualFiberH N p u)=Real.log N*
      (1-Real.log p/Real.log N-Real.log u/Real.log N) := by
  have hNp : (0 : ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hpp : (0 : ℝ)<p := by exact_mod_cast hp
  have hup : (0 : ℝ)<u := by exact_mod_cast hu
  have hL : 0<Real.log N := Real.log_pos (by exact_mod_cast hN)
  unfold actualFiberH
  rw [Real.log_div hNp.ne' (mul_ne_zero hpp.ne' hup.ne'),
    Real.log_mul hpp.ne' hup.ne']
  field_simp [hL.ne']
  <;> ring

theorem actualFiberH_log_bounds {N p u : ℕ} {a lam : ℝ}
    (hN : 1<N) (hp : p.Prime) (hu : u.Prime) (ha : 0≤a)
    (hpl : a<Real.log p/Real.log N) (hpu : Real.log p/Real.log N≤lam)
    (hul : a<Real.log u/Real.log N) (huu : Real.log u/Real.log N≤lam) :
    0<actualFiberH N p u ∧
      (1-2*lam)*Real.log N≤Real.log (actualFiberH N p u) ∧
      Real.log (actualFiberH N p u)≤(1-2*a)*Real.log N ∧
      Real.log (actualFiberH N p u)≤Real.log N := by
  have hNp : (0 : ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hpp : (0 : ℝ)<p := by exact_mod_cast hp.pos
  have hup : (0 : ℝ)<u := by exact_mod_cast hu.pos
  have hL : 0<Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hH : 0<actualFiberH N p u := div_pos hNp (mul_pos hpp hup)
  have he : Real.log (actualFiberH N p u)=Real.log N-Real.log p-Real.log u := by
    unfold actualFiberH
    rw [Real.log_div hNp.ne' (mul_ne_zero hpp.ne' hup.ne'),
      Real.log_mul hpp.ne' hup.ne']
    ring
  have hpl' := (lt_div_iff₀ hL).mp hpl
  have hpu' := (div_le_iff₀ hL).mp hpu
  have hul' := (lt_div_iff₀ hL).mp hul
  have huu' := (div_le_iff₀ hL).mp huu
  refine ⟨hH, ?_, ?_, ?_⟩
  · rw [he]
    nlinarith
  · rw [he]
    nlinarith
  · rw [he]
    linarith [Real.log_natCast_nonneg p,Real.log_natCast_nonneg u]

theorem actualFiberCount_uniform_primeBox (s : Shell) {a lam eps : ℝ}
    (ha : (3 : ℝ)/10<a) (haα : a<(8 : ℝ)/25)
    (hlam : lam<(1 : ℝ)/2) (heps : 0<eps) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ p u : ℕ, p.Prime → u.Prime →
      a<Real.log p/Real.log N → Real.log p/Real.log N≤lam →
      a<Real.log u/Real.log N → Real.log u/Real.log N≤lam →
      actualFiberCount s N p u≤
        (8+eps)*singularSeries N*shellLength s N/
          ((p : ℝ)*u*(Real.log (actualFiberH N p u))^2)+
        2048*actualFiberH N p u/(Real.log N)^6 := by
  have hγ : 0<1-2*lam := by linarith
  have hsieve := affine_sieve_reciprocal_uniform hγ heps
  have hrough := affineSieveLevel_below_rough (α:=(8 : ℝ)/25)
    (β:=1-2*a) (eta:=interiorEta s) (interiorEta_pos s) (by linarith)
  filter_upwards [hsieve,hrough,eventually_ge_atTop 2] with N hs hr hN2
  intro hN p u hp hu hpl hpu hul huu
  have hN1 : 1<N := by omega
  have hN0 : 0<N := by omega
  obtain ⟨hH,hlow,hupp,huppN⟩ :=
    actualFiberH_log_bounds hN1 hp hu (by linarith : 0≤a) hpl hpu hul huu
  obtain ⟨hR,hmain,herror⟩ := hs hN (actualFiberH N p u) hH hlow huppN
  have hroughN := hr (actualFiberH N p u) hH hupp
  have hfinite := actualFiberCount_sieve_upper_absorbed s N
    (affineSieveLevel N (actualFiberH N p u)) p u hN hN0 hR hroughN
  have hT : 0≤shellLength s N/((p : ℝ)*u) := by
    exact div_nonneg (shellLength_pos s hN0).le (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hmain hT
  have herr := mul_le_mul_of_nonneg_left herror (by norm_num : (0 : ℝ)≤2)
  have hlogN : 0<Real.log N := Real.log_pos (by exact_mod_cast hN1)
  have hlogH : 0<Real.log (actualFiberH N p u) :=
    (mul_pos hγ hlogN).trans_le hlow
  have hpp : (0 : ℝ)<p := by exact_mod_cast hp.pos
  have hup : (0 : ℝ)<u := by exact_mod_cast hu.pos
  calc
    _ ≤(shellLength s N/((p : ℝ)*u))/
        twoRootSelbergDenominator N (affineSieveLevel N (actualFiberH N p u))+
        2*((affineSieveLevel N (actualFiberH N p u) : ℝ)^2*
          (1+Real.log (affineSieveLevel N (actualFiberH N p u)))^10) := hfinite
    _ ≤(shellLength s N/((p : ℝ)*u))*
        ((8+eps)*singularSeries N/(Real.log (actualFiberH N p u))^2)+
        2*(1024*actualFiberH N p u/(Real.log N)^6) := by
      rw [div_eq_mul_inv]
      simpa only [one_div] using add_le_add hmul herr
    _ =_ := by
      field_simp [hpp.ne',hup.ne',hlogH.ne',hlogN.ne']
      <;> ring

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.actualFiberCount_uniform_primeBox
