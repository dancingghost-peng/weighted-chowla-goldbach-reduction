import Fractional.IntervalResidueError
import Fractional.AffineRootProduct

/-! Literal affine interval divisibility counts, with the CRT density and
an error bounded by the actual number of roots. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.PublicSupplement.Fractional

theorem integer_interval_residueSet_error (a b : ℤ) (q : ℕ) [NeZero q]
    (S : Finset (ZMod q)) (hab : a ≤ b) :
    |(((Finset.Ico a b).filter (fun t : ℤ => (t : ZMod q) ∈ S)).card : ℝ) -
      S.card * (((b : ℝ)-a)/(q : ℝ))| ≤ S.card := by
  have hcard : (((Finset.Ico a b).filter
      (fun t : ℤ => (t : ZMod q) ∈ S)).card : ℝ) =
      ∑ r ∈ S, (((Finset.Ico a b).filter
        (fun t : ℤ => (t : ZMod q) = r)).card : ℝ) := by
    exact_mod_cast (Finset.sum_card_fiberwise_eq_card_filter
      (Finset.Ico a b) S (fun t : ℤ => (t : ZMod q))).symm
  rw [hcard]
  calc
    _ = |∑ r ∈ S, ((((Finset.Ico a b).filter
        (fun t : ℤ => (t : ZMod q) = r)).card : ℝ) -
          (((b : ℝ)-a)/(q : ℝ)))| := by
      rw [Finset.sum_sub_distrib]
      simp
    _ ≤ ∑ r ∈ S, |(((Finset.Ico a b).filter
        (fun t : ℤ => (t : ZMod q) = r)).card : ℝ) -
          (((b : ℝ)-a)/(q : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ S, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro r hr
      exact integer_interval_zmod_residue_error a b q r hab
    _ = S.card := by simp

theorem affine_interval_count_error (a b A B p u : ℤ) (q : ℕ) [NeZero q]
    (hab : a ≤ b) :
    |(((Finset.Ico a b).filter
        (fun t => q ∣ affineProductValue A B p u t)).card : ℝ) -
      affineRootCount A B p u q * (((b : ℝ)-a)/(q : ℝ))| ≤
      affineRootCount A B p u q := by
  let S : Finset (ZMod q) := Finset.univ.filter
    (fun t => affinePolynomial A B p u t = 0)
  have hcard : S.card = affineRootCount A B p u q := by
    unfold affineRootCount
    change S.card = Nat.card {t : ZMod q // affinePolynomial A B p u t = 0}
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hf : (Finset.Ico a b).filter (fun t : ℤ => (t : ZMod q) ∈ S) =
      (Finset.Ico a b).filter (fun t => q ∣ affineProductValue A B p u t) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S,
      affineProductValue_dvd_iff_root]
  have h := integer_interval_residueSet_error a b q S hab
  rwa [hf, hcard] at h

theorem affine_interval_twoRoot_error (a b A B p u : ℤ) (q N : ℕ)
    (hq : Squarefree q) (hab : a ≤ b) (hrelation : p*A+u*B = N)
    (hp : ∀ ell ∈ q.primeFactors, (p : ZMod ell) ≠ 0)
    (hu : ∀ ell ∈ q.primeFactors, (u : ZMod ell) ≠ 0) :
    |(((Finset.Ico a b).filter
        (fun t => q ∣ affineProductValue A B p u t)).card : ℝ) -
      (∏ ell ∈ q.primeFactors, (twoRootCount N ell : ℝ)) *
        (((b : ℝ)-a)/(q : ℝ))| ≤
      ∏ ell ∈ q.primeFactors, (twoRootCount N ell : ℝ) := by
  letI : NeZero q := ⟨hq.ne_zero⟩
  have h := affine_interval_count_error a b A B p u q hab
  rw [affineRootCount_eq_twoRootProduct q N hq A B p u hrelation hp hu] at h
  simpa only [Nat.cast_prod] using h

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.affine_interval_count_error
#print axioms GoldbachChowla.PublicSupplement.Fractional.affine_interval_twoRoot_error
