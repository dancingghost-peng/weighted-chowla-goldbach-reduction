import Fractional.CorrectionUniformBounds
import GoldbachChowla.Analytic.SingularSeriesPositive

/-! A uniform logarithmic upper bound on the literal Goldbach singular
series. Its exponent is deliberately nonoptimal and sufficient to make
the denominator error relative to its main term vanish. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.PublicSupplement.Fractional

theorem singular_correction_le_cube {p : ℕ} (hp : 2<p) :
    ((p : ℝ)-1)/((p : ℝ)-2)≤(1+1/(p : ℝ))^3 := by
  have hp3 : (3 : ℝ)≤p := by exact_mod_cast (show 3≤p by omega)
  have hp0 : (0 : ℝ)<p := by linarith
  have hpm2 : 0<(p : ℝ)-2 := by linarith
  have hrec : 1/((p : ℝ)-2)≤3/(p : ℝ) := by
    apply (div_le_div_iff₀ hpm2 hp0).mpr
    linarith
  have heq : ((p : ℝ)-1)/((p : ℝ)-2)=1+1/((p : ℝ)-2) := by
    field_simp
    ring
  rw [heq]
  have hrec' : 1/((p : ℝ)-2)≤3*(1/(p : ℝ)) := by
    simpa only [div_eq_mul_inv,one_mul] using hrec
  have hnonneg : 0≤1/(p : ℝ) := by positivity
  have hpow : 0≤(1/(p : ℝ))^3 := by positivity
  nlinarith [sq_nonneg (1/(p : ℝ))]

theorem singularSeries_le_prime_product_cube (N : ℕ) :
    singularSeries N≤2*primeEulerProduct*
      (∏ p∈N.primeFactors,(1+1/(p : ℝ)))^3 := by
  change 2*primeEulerProduct*
      (∏ p∈N.primeFactors.filter (fun p => 2<p),((p : ℝ)-1)/((p : ℝ)-2))≤_
  have hbase : 0<2*primeEulerProduct := mul_pos (by norm_num) primeEulerProduct_pos
  apply mul_le_mul_of_nonneg_left _ hbase.le
  rw [Finset.prod_filter,← Finset.prod_pow]
  apply Finset.prod_le_prod₀
  · intro p hp
    split_ifs with hpp
    · have hpr : (2 : ℝ)<p := by exact_mod_cast hpp
      exact div_nonneg (by linarith) (by linarith)
    · norm_num
  · intro p hp
    split_ifs with hpp
    · exact singular_correction_le_cube hpp
    · have h0 : 0≤1/(p : ℝ) := by positivity
      have hsq : 0≤(1/(p : ℝ))^2 := sq_nonneg _
      have hcube : 0≤(1/(p : ℝ))^3 := by positivity
      nlinarith

theorem singularSeries_uniform_loglog_cube :
    ∃ C : ℝ,0<C ∧ ∀ N : ℕ,N≠0 → 2≤Real.log N →
      singularSeries N≤C*(Real.log (Real.log N))^3 := by
  obtain ⟨D,hD,hbounds⟩ := primeFactors_uniform_loglog_bounds
  have hbase : 0<2*primeEulerProduct := mul_pos (by norm_num) primeEulerProduct_pos
  refine ⟨2*primeEulerProduct*D^3,mul_pos hbase (pow_pos hD _),?_⟩
  intro N hN hL
  have hprod := (hbounds N hN hL).1
  have hnonneg : 0≤∏ p∈N.primeFactors,(1+1/(p : ℝ)) := by positivity
  have hpow := pow_le_pow_left₀ hnonneg hprod 3
  apply (singularSeries_le_prime_product_cube N).trans
  have hm := mul_le_mul_of_nonneg_left hpow hbase.le
  nlinarith only [hm]

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.singularSeries_uniform_loglog_cube
