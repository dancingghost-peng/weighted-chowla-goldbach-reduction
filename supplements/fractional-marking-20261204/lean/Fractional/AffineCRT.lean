import Fractional.SelbergFinite
import Mathlib.Data.ZMod.Basic

/-! Actual affine polynomial root counts and their CRT multiplicativity.
No root-density estimate is assumed. Interval-count errors are a
separate interface and are not asserted by this file. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.PublicSupplement.Fractional

def affinePolynomial {K : Type*} [Ring K] (A B p u : ℤ) (t : K) : K :=
  ((A : K) + (u : K) * t) * ((B : K) - (p : K) * t)

def AffineRoots (K : Type*) [Ring K] (A B p u : ℤ) :=
  {t : K // affinePolynomial A B p u t = 0}

instance {K : Type*} [Ring K] [Fintype K] (A B p u : ℤ) :
    Fintype (AffineRoots K A B p u) :=
  inferInstanceAs (Fintype {t : K // affinePolynomial A B p u t = 0})

def affineRootsEquiv {K S : Type*} [Ring K] [Ring S]
    (e : K ≃+* S) (A B p u : ℤ) :
    AffineRoots K A B p u ≃ AffineRoots S A B p u :=
  Equiv.subtypeEquiv e.toEquiv (fun t => by
    constructor
    · intro ht
      have h := congrArg e ht
      simpa [affinePolynomial] using h
    · intro ht
      apply e.injective
      simpa [affinePolynomial] using ht)

def affineRootsProdEquiv {K S : Type*} [Ring K] [Ring S]
    (A B p u : ℤ) :
    AffineRoots (K × S) A B p u ≃
      AffineRoots K A B p u × AffineRoots S A B p u where
  toFun t :=
    (⟨t.val.1, by
      have h := congrArg Prod.fst t.property
      simpa [affinePolynomial] using h⟩,
     ⟨t.val.2, by
      have h := congrArg Prod.snd t.property
      simpa [affinePolynomial] using h⟩)
  invFun t := ⟨(t.1.val, t.2.val), by
    apply Prod.ext
    · simpa [affinePolynomial] using t.1.property
    · simpa [affinePolynomial] using t.2.property⟩
  left_inv t := by apply Subtype.ext; rfl
  right_inv t := by rcases t with ⟨t1,t2⟩; rfl

theorem affineRoots_card_crt (m n : ℕ) [NeZero m] [NeZero n]
    (hmn : m.Coprime n) (A B p u : ℤ) :
    Nat.card (AffineRoots (ZMod (m*n)) A B p u) =
      Nat.card (AffineRoots (ZMod m) A B p u) *
        Nat.card (AffineRoots (ZMod n) A B p u) := by
  letI : NeZero (m*n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  have h := Nat.card_congr
    ((affineRootsEquiv (ZMod.chineseRemainder hmn) A B p u).trans
      (affineRootsProdEquiv A B p u))
  simpa only [Nat.card_prod] using h

theorem affineRoots_prime_card (ell : ℕ) [Fact ell.Prime]
    (A B p u : ℤ) (hp : (p : ZMod ell) ≠ 0) (hu : (u : ZMod ell) ≠ 0) :
    Nat.card (AffineRoots (ZMod ell) A B p u) =
      if (p : ZMod ell) * (A : ZMod ell) + (u : ZMod ell) * (B : ZMod ell) = 0
        then 1 else 2 := by
  change Nat.card {t : ZMod ell // affinePolynomial A B p u t = 0} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change (Finset.univ.filter (fun t : ZMod ell =>
    ((A : ZMod ell) + (u : ZMod ell) * t) *
      ((B : ZMod ell) - (p : ZMod ell) * t) = 0)).card = _
  exact affine_product_root_count (A : ZMod ell) (B : ZMod ell)
    (p : ZMod ell) (u : ZMod ell) hp hu

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.affineRoots_card_crt
#print axioms GoldbachChowla.PublicSupplement.Fractional.affineRoots_prime_card
