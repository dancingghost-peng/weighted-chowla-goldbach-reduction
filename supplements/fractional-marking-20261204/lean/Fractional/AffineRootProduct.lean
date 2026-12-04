import Fractional.AffineCRT
import Fractional.UniformSieve
import Fractional.IndexedSieve

/-! The actual affine root count at every squarefree modulus. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.PublicSupplement.Fractional

def affineRootCount (A B p u : ℤ) (q : ℕ) : ℕ :=
  Nat.card (AffineRoots (ZMod q) A B p u)

@[simp] theorem affineRootCount_one (A B p u : ℤ) :
    affineRootCount A B p u 1 = 1 := by
  unfold affineRootCount
  let e : AffineRoots (ZMod 1) A B p u ≃ ZMod 1 :=
    { toFun := Subtype.val
      invFun := fun t => ⟨t, Subsingleton.elim _ _⟩
      left_inv := fun t => by apply Subtype.ext; rfl
      right_inv := fun t => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]

theorem affineRootCount_prod (S : Finset ℕ)
    (hS : ∀ ell ∈ S, ell.Prime) (A B p u : ℤ) :
    affineRootCount A B p u (∏ ell ∈ S, ell) =
      ∏ ell ∈ S, affineRootCount A B p u ell := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert ell S hn ih =>
    have hell : ell.Prime := hS ell (Finset.mem_insert_self _ _)
    have hsub : ∀ r ∈ S, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have hcop : ell.Coprime (∏ r ∈ S, r) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro r hr
      apply (Nat.coprime_primes hell (hsub r hr)).mpr
      intro he
      exact hn (he ▸ hr)
    letI : NeZero ell := ⟨hell.ne_zero⟩
    letI : NeZero (∏ r ∈ S, r) :=
      ⟨Finset.prod_ne_zero_iff.mpr (fun r hr => (hsub r hr).ne_zero)⟩
    rw [Finset.prod_insert hn, Finset.prod_insert hn]
    change Nat.card (AffineRoots (ZMod (ell * ∏ r ∈ S, r)) A B p u) = _
    rw [affineRoots_card_crt ell _ hcop]
    change affineRootCount A B p u ell * affineRootCount A B p u (∏ r ∈ S, r) = _
    rw [ih hsub]

theorem affineRootCount_squarefree (q : ℕ) (hq : Squarefree q) (A B p u : ℤ) :
    affineRootCount A B p u q =
      ∏ ell ∈ q.primeFactors, affineRootCount A B p u ell := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hq]
  exact affineRootCount_prod _ (fun ell hell => Nat.prime_of_mem_primeFactors hell) A B p u

theorem affineRootCount_eq_twoRootProduct (q N : ℕ) (hq : Squarefree q)
    (A B p u : ℤ) (hrelation : p*A+u*B = N)
    (hp : ∀ ell ∈ q.primeFactors, (p : ZMod ell) ≠ 0)
    (hu : ∀ ell ∈ q.primeFactors, (u : ZMod ell) ≠ 0) :
    affineRootCount A B p u q = ∏ ell ∈ q.primeFactors, twoRootCount N ell := by
  rw [affineRootCount_squarefree q hq]
  apply Finset.prod_congr rfl
  intro ell hell
  letI : Fact ell.Prime := ⟨Nat.prime_of_mem_primeFactors hell⟩
  unfold affineRootCount
  rw [affineRoots_prime_card ell A B p u (hp ell hell) (hu ell hell)]
  have hcast : (p : ZMod ell)*(A : ZMod ell)+(u : ZMod ell)*(B : ZMod ell) =
      (N : ZMod ell) := by
    have hh := congrArg (fun z : ℤ => (z : ZMod ell)) hrelation
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hh
  rw [hcast]
  simp only [ZMod.natCast_eq_zero_iff, twoRootCount]

theorem affineProductValue_dvd_iff_root (q : ℕ) (A B p u t : ℤ) :
    q ∣ affineProductValue A B p u t ↔
      affinePolynomial A B p u (t : ZMod q) = 0 := by
  rw [affineProductValue, ← Int.natCast_dvd_natCast, Int.natCast_natAbs,
    dvd_abs, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [affinePolynomial, Int.cast_mul, Int.cast_add, Int.cast_sub]

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.affineRootCount_eq_twoRootProduct
#print axioms GoldbachChowla.PublicSupplement.Fractional.affineProductValue_dvd_iff_root
