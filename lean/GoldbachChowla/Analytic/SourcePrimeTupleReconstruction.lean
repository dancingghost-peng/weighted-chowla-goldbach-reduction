import GoldbachChowla.Analytic.SourcePrimeProducts
import Mathlib.Data.List.Sort
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Squarefree

/-! Exact reconstruction from strictly increasing prime tuples.
The finite tuple carriers remain arbitrary, so all source, shape, shell,
and charge predicates may be retained in those carriers. No distribution
estimate is assumed. The varying-length version needs no length bound. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

theorem sourceStrictPrimeTuple_ofFn_eq_primeFactorsList {k n : ℕ}
    (x : Fin k → ℕ) (hprime : ∀ i, (x i).Prime) (hstrict : StrictMono x)
    (hprod : (∏ i, x i) = n) : List.ofFn x = n.primeFactorsList := by
  have hperm : (List.ofFn x).Perm n.primeFactorsList :=
    Nat.primeFactorsList_unique (by simpa only [List.prod_ofFn] using hprod) (by
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact hprime i)
  exact List.Perm.eq_of_sortedLE hstrict.sortedLT_ofFn.sortedLE
    (Nat.primeFactorsList_sorted n) hperm

theorem sourceStrictPrimeTuple_factor_length {k n : ℕ}
    (x : Fin k → ℕ) (hprime : ∀ i, (x i).Prime) (hstrict : StrictMono x)
    (hprod : (∏ i, x i) = n) : n.primeFactorsList.length = k := by
  have h := congrArg List.length
    (sourceStrictPrimeTuple_ofFn_eq_primeFactorsList x hprime hstrict hprod)
  simpa only [List.length_ofFn] using h.symm

theorem sourceStrictPrimeTuple_product_squarefree {k : ℕ}
    (x : Fin k → ℕ) (hprime : ∀ i, (x i).Prime) (hstrict : StrictMono x) :
    Squarefree (∏ i, x i) := by
  have hn : (∏ i, x i) ≠ 0 :=
    Nat.ne_of_gt (Finset.prod_pos (fun i _ => (hprime i).pos))
  apply (Nat.squarefree_iff_nodup_primeFactorsList hn).mpr
  rw [← sourceStrictPrimeTuple_ofFn_eq_primeFactorsList x hprime hstrict rfl]
  exact hstrict.sortedLT_ofFn.nodup

def sourceCanonicalPrimeTuple (n : ℕ) : Fin n.primeFactorsList.length → ℕ :=
  n.primeFactorsList.get

@[simp] theorem ofFn_sourceCanonicalPrimeTuple (n : ℕ) :
    List.ofFn (sourceCanonicalPrimeTuple n) = n.primeFactorsList :=
  List.ofFn_get _

theorem sourceCanonicalPrimeTuple_prime (n : ℕ) :
    ∀ i, (sourceCanonicalPrimeTuple n i).Prime := by
  intro i
  have hmem : sourceCanonicalPrimeTuple n i ∈ List.ofFn (sourceCanonicalPrimeTuple n) :=
    List.mem_ofFn.mpr ⟨i, rfl⟩
  rw [ofFn_sourceCanonicalPrimeTuple] at hmem
  exact Nat.prime_of_mem_primeFactorsList hmem

theorem sourceCanonicalPrimeTuple_strictMono (n : ℕ) (hn : Squarefree n) :
    StrictMono (sourceCanonicalPrimeTuple n) :=
  ((Nat.primeFactorsList_sorted n).sortedLT_of_nodup hn.nodup_primeFactorsList).strictMono_get

theorem sourceCanonicalPrimeTuple_product (n : ℕ) (hn : n ≠ 0) :
    (∏ i, sourceCanonicalPrimeTuple n i) = n := by
  have h := congrArg List.prod (ofFn_sourceCanonicalPrimeTuple n)
  simpa only [List.prod_ofFn, Nat.prod_primeFactorsList hn] using h

theorem sourceCanonicalPrimeTuple_unique (n : ℕ)
    (x : Fin n.primeFactorsList.length → ℕ) (hprime : ∀ i, (x i).Prime)
    (hstrict : StrictMono x) (hprod : (∏ i, x i) = n) :
    x = sourceCanonicalPrimeTuple n := by
  apply List.ofFn_injective
  exact (sourceStrictPrimeTuple_ofFn_eq_primeFactorsList x hprime hstrict hprod).trans
    (ofFn_sourceCanonicalPrimeTuple n).symm

theorem source_existsUnique_strictPrimeTuple (n k : ℕ) (hn : Squarefree n)
    (hlen : n.primeFactorsList.length = k) :
    ∃! x : Fin k → ℕ, (∀ i, (x i).Prime) ∧ StrictMono x ∧ (∏ i, x i) = n := by
  subst k
  refine ⟨sourceCanonicalPrimeTuple n,
    ⟨sourceCanonicalPrimeTuple_prime n, sourceCanonicalPrimeTuple_strictMono n hn,
      sourceCanonicalPrimeTuple_product n hn.ne_zero⟩, ?_⟩
  intro x hx
  exact sourceCanonicalPrimeTuple_unique n x hx.1 hx.2.1 hx.2.2

theorem sourceStrictPrimeTuples_product_injOn {k : ℕ} (S : Finset (Fin k → ℕ))
    (hprime : ∀ x ∈ S, ∀ i, (x i).Prime)
    (hstrict : ∀ x ∈ S, StrictMono x) :
    Set.InjOn (fun x : Fin k → ℕ => ∏ i, x i) (↑S : Set (Fin k → ℕ)) := by
  intro x hx y hy hprod
  apply List.ofFn_injective
  calc
    List.ofFn x = (∏ i, x i).primeFactorsList :=
      sourceStrictPrimeTuple_ofFn_eq_primeFactorsList x (hprime x hx) (hstrict x hx) rfl
    _ = (∏ i, y i).primeFactorsList := congrArg Nat.primeFactorsList hprod
    _ = List.ofFn y :=
      (sourceStrictPrimeTuple_ofFn_eq_primeFactorsList y (hprime y hy) (hstrict y hy) rfl).symm

theorem sourceStrictPrimeTuples_card_image {k : ℕ} (S : Finset (Fin k → ℕ))
    (hprime : ∀ x ∈ S, ∀ i, (x i).Prime) (hstrict : ∀ x ∈ S, StrictMono x) :
    (S.image (fun x => ∏ i, x i)).card = S.card :=
  Finset.card_image_of_injOn (sourceStrictPrimeTuples_product_injOn S hprime hstrict)

theorem sourceStrictPrimeTuples_sum_image {k : ℕ} (S : Finset (Fin k → ℕ))
    (hprime : ∀ x ∈ S, ∀ i, (x i).Prime) (hstrict : ∀ x ∈ S, StrictMono x)
    (w : ℕ → ℝ) :
    (∑ n ∈ S.image (fun x => ∏ i, x i), w n) = ∑ x ∈ S, w (∏ i, x i) :=
  Finset.sum_image (sourceStrictPrimeTuples_product_injOn S hprime hstrict)

theorem sourceStrictPrimeTuples_sum_le {k : ℕ} (S : Finset (Fin k → ℕ))
    (T : Finset ℕ) (w : ℕ → ℝ)
    (hprime : ∀ x ∈ S, ∀ i, (x i).Prime) (hstrict : ∀ x ∈ S, StrictMono x)
    (hmap : ∀ x ∈ S, (∏ i, x i) ∈ T) (hw : ∀ n ∈ T, 0 ≤ w n) :
    (∑ x ∈ S, w (∏ i, x i)) ≤ ∑ n ∈ T, w n := by
  rw [← sourceStrictPrimeTuples_sum_image S hprime hstrict w]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    exact hmap x hx
  · intro n hn _
    exact hw n hn

def sourcePrimeSigmaProduct (x : Σ k : ℕ, Fin k → ℕ) : ℕ := ∏ i, x.2 i

theorem sourceStrictPrimeSigmaTuples_product_injOn
    (S : Finset (Σ k : ℕ, Fin k → ℕ))
    (hprime : ∀ x ∈ S, ∀ i, (x.2 i).Prime)
    (hstrict : ∀ x ∈ S, StrictMono x.2) :
    Set.InjOn sourcePrimeSigmaProduct (↑S : Set (Σ k : ℕ, Fin k → ℕ)) := by
  intro u hu v hv hprod
  rcases u with ⟨k, x⟩
  rcases v with ⟨l, y⟩
  change (∏ i, x i) = (∏ i, y i) at hprod
  have hlists : List.ofFn x = List.ofFn y := by
    calc
      List.ofFn x = (∏ i, x i).primeFactorsList :=
        sourceStrictPrimeTuple_ofFn_eq_primeFactorsList x (hprime ⟨k, x⟩ hu)
          (hstrict ⟨k, x⟩ hu) rfl
      _ = (∏ i, y i).primeFactorsList := congrArg Nat.primeFactorsList hprod
      _ = List.ofFn y :=
        (sourceStrictPrimeTuple_ofFn_eq_primeFactorsList y (hprime ⟨l, y⟩ hv)
          (hstrict ⟨l, y⟩ hv) rfl).symm
  have hlength : k = l := by
    simpa only [List.length_ofFn] using congrArg List.length hlists
  subst l
  have hxy : x = y := List.ofFn_injective hlists
  subst y
  rfl

theorem sourceStrictPrimeSigmaTuples_card_image
    (S : Finset (Σ k : ℕ, Fin k → ℕ))
    (hprime : ∀ x ∈ S, ∀ i, (x.2 i).Prime)
    (hstrict : ∀ x ∈ S, StrictMono x.2) :
    (S.image sourcePrimeSigmaProduct).card = S.card :=
  Finset.card_image_of_injOn (sourceStrictPrimeSigmaTuples_product_injOn S hprime hstrict)

theorem sourceStrictPrimeSigmaTuples_sum_image
    (S : Finset (Σ k : ℕ, Fin k → ℕ))
    (hprime : ∀ x ∈ S, ∀ i, (x.2 i).Prime)
    (hstrict : ∀ x ∈ S, StrictMono x.2) (w : ℕ → ℝ) :
    (∑ n ∈ S.image sourcePrimeSigmaProduct, w n) =
      ∑ x ∈ S, w (sourcePrimeSigmaProduct x) :=
  Finset.sum_image (sourceStrictPrimeSigmaTuples_product_injOn S hprime hstrict)

theorem sourceStrictPrimeSigmaTuples_sum_le
    (S : Finset (Σ k : ℕ, Fin k → ℕ)) (T : Finset ℕ) (w : ℕ → ℝ)
    (hprime : ∀ x ∈ S, ∀ i, (x.2 i).Prime)
    (hstrict : ∀ x ∈ S, StrictMono x.2)
    (hmap : ∀ x ∈ S, sourcePrimeSigmaProduct x ∈ T) (hw : ∀ n ∈ T, 0 ≤ w n) :
    (∑ x ∈ S, w (sourcePrimeSigmaProduct x)) ≤ ∑ n ∈ T, w n := by
  rw [← sourceStrictPrimeSigmaTuples_sum_image S hprime hstrict w]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    exact hmap x hx
  · intro n hn _
    exact hw n hn

end GoldbachChowla
