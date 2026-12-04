import Fractional.FiberAnalyticMain
import Fractional.AffineSieveApplication

/-! The actual affine upper sieve with the uniform analytic denominator.
The only assumptions describe the affine equation, its interval, and
the nonvanishing of its two coefficients at the sieve primes. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Topology

namespace GoldbachChowla.PublicSupplement.Fractional

theorem affine_interval_sieve_uniform {γ eps : ℝ} (hγ : 0 < γ) (heps : 0 < eps) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ H : ℝ, 0 < H →
      γ*Real.log N ≤ Real.log H → Real.log H ≤ Real.log N →
      ∀ a b A B p u : ℤ, a ≤ b → p*A+u*B = N →
      (∀ ell, ell.Prime → ell ≤ affineSieveLevel N H → (p : ZMod ell) ≠ 0) →
      (∀ ell, ell.Prime → ell ≤ affineSieveLevel N H → (u : ZMod ell) ≠ 0) →
      (∑ t ∈ Finset.Ico a b,
        if (primorial (affineSieveLevel N H)).Coprime (affineProductValue A B p u t)
          then (1 : ℝ) else 0) ≤
        (8+eps)*singularSeries N*((b : ℝ)-a)/(Real.log H)^2 +
          1024*H/(Real.log N)^6 := by
  filter_upwards [affine_sieve_reciprocal_uniform hγ heps] with N hNall
  intro hN H hH hlow hupp a b A B p u hab hrelation hp hu
  obtain ⟨hR,hmain,herr⟩ := hNall hN H hH hlow hupp
  have hfinite := affine_interval_sieve_upper N (affineSieveLevel N H)
    hN hR a b A B p u hab hrelation hp hu
  have hlen : 0 ≤ (b : ℝ)-a := sub_nonneg.mpr (by exact_mod_cast hab)
  have hm := mul_le_mul_of_nonneg_left hmain hlen
  have hm' : ((b : ℝ)-a)/twoRootSelbergDenominator N (affineSieveLevel N H) ≤
      (8+eps)*singularSeries N*((b : ℝ)-a)/(Real.log H)^2 := by
    convert hm using 1 <;> ring
  exact hfinite.trans (add_le_add hm' herr)

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.affine_interval_sieve_uniform
