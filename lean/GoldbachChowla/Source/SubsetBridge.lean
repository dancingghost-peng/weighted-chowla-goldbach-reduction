import GoldbachChowla.Source.RoughSupport
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

/-- A sublist of the ordered prime-factor list is already the canonical
prime-factor list of its product. Multiplicity has not been discarded. -/
theorem primeFactorsList_prod_of_sublist (n : ℕ) (V : List ℕ)
    (hV : V.Sublist n.primeFactorsList) : V.prod.primeFactorsList = V := by
  have hp : V.Perm V.prod.primeFactorsList :=
    Nat.primeFactorsList_unique rfl (fun p hp =>
      Nat.prime_of_mem_primeFactorsList (hV.subset hp))
  exact (List.Perm.eq_of_pairwise'
    ((Nat.primeFactorsList_sorted n).pairwise.sublist hV)
    (Nat.primeFactorsList_sorted V.prod).pairwise hp).symm

/-- The squarefree hypothesis is precisely what prevents repeated equal
index selections from being lost by `toFinset`. -/
theorem sum_divisors_eq_sublists_prod (n : ℕ) (hsq : Squarefree n) (f : ℕ → ℝ) :
    (∑ d ∈ n.divisors, f d) =
      (n.primeFactorsList.sublists.map (fun V => f V.prod)).sum := by
  classical
  calc
    _ = ∑ V ∈ n.primeFactorsList.sublists.toFinset, f V.prod := by
      apply Finset.sum_bij (fun d _ => d.primeFactorsList)
      · intro d hd
        apply List.mem_toFinset.mpr
        exact List.mem_sublists.mpr
          (Nat.primeFactorsList_sublist_of_dvd (Nat.dvd_of_mem_divisors hd) hsq.ne_zero)
      · intro d hd e he hde
        have hd0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
        have he0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors he)
        calc
          d = d.primeFactorsList.prod := (Nat.prod_primeFactorsList hd0).symm
          _ = e.primeFactorsList.prod := congrArg List.prod hde
          _ = e := Nat.prod_primeFactorsList he0
      · intro V hV
        have hsub := List.mem_sublists.mp (List.mem_toFinset.mp hV)
        have hdvd : V.prod ∣ n := by
          have h := hsub.prod_dvd_prod
          simpa only [Nat.prod_primeFactorsList hsq.ne_zero] using h
        exact ⟨V.prod, Nat.mem_divisors.mpr ⟨hdvd, hsq.ne_zero⟩,
          primeFactorsList_prod_of_sublist n V hsub⟩
      · intro d hd
        rw [Nat.prod_primeFactorsList (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))]
    _ = _ := List.sum_toFinset _ hsq.nodup_primeFactorsList.sublists

theorem integerDivisorWeight_eq_explicitWeight_of_rough (n d : ℕ) (hn : 1 < n)
    (hd : d ∣ n) (hd0 : d ≠ 0) (hrough : AllPrimeFactorsRough n) :
    integerDivisorWeight n d = explicitWeight (logVector d n) := by
  rw [integerDivisorWeight_of_rough n d hd hd0 hrough]
  by_cases hg : explicitWeight (logVector d n) = 0
  · simp [hg]
  · have hlo := (explicitWeight_support hg).2.2
    rw [logVector_sum d n hd0] at hlo
    have hcut : Real.log (d : ℝ) / Real.log (n : ℝ) ≤ (11/24 : ℝ) := by
      unfold weightTheta at hlo
      linarith
    have hc := (divisor_cutoff_iff_log d n (Nat.pos_of_ne_zero hd0) hn).2 hcut
    simp [hc]

/-- The actual divisor weight agrees with the index-subset expression on
rough squarefree integers. The atom/coagulation condition is not needed for
this identity: global support of the explicit weight already pays the cutoff. -/
theorem integerWeight_eq_indexSubsetSum_of_rough_squarefree (n : ℕ) (hn : 1 < n)
    (hrough : AllPrimeFactorsRough n) (hsq : Squarefree n) :
    integerWeight n = indexSubsetSum (logVector n n) := by
  calc
    integerWeight n = ∑ d ∈ n.divisors, explicitWeight (logVector d n) := by
      unfold integerWeight
      rw [if_neg (not_le.mpr hn)]
      apply Finset.sum_congr rfl
      intro d hd
      exact integerDivisorWeight_eq_explicitWeight_of_rough n d hn
        (Nat.dvd_of_mem_divisors hd) (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)) hrough
    _ = (n.primeFactorsList.sublists.map
          (fun V => explicitWeight (logVector V.prod n))).sum :=
      sum_divisors_eq_sublists_prod n hsq _
    _ = (n.primeFactorsList.sublists.map
          (fun V => explicitWeight
            (V.map (fun p : ℕ => Real.log (p : ℝ) / Real.log (n : ℝ))))).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro V hV
      have hsub := List.mem_sublists.mp hV
      unfold logVector
      rw [primeFactorsList_prod_of_sublist n V hsub]
    _ = indexSubsetSum (logVector n n) := by
      simp only [indexSubsetSum, logVector, List.sublists_map, List.map_map, Function.comp_def]

theorem logVector_weightH_of_rough_composite (n : ℕ) (hn : 1 < n)
    (hrough : AllPrimeFactorsRough n) (hcoag : CoagulationRegion (logVector n n))
    (hcomposite : ¬ n.Prime) : WeightH (logVector n n) := by
  refine ⟨hcoag, ?_, ?_⟩
  · simpa only [weightNu] using logVector_coordinate_ge_of_rough n hn hrough
  · rw [logVector_length]
    have hpos : 0 < n.primeFactorsList.length := by
      simpa only [ArithmeticFunction.cardFactors_apply] using
        (ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hn)
    have hone : n.primeFactorsList.length ≠ 1 := by
      intro h
      apply hcomposite
      exact ArithmeticFunction.cardFactors_eq_one_iff_prime.mp
        (by simpa only [ArithmeticFunction.cardFactors_apply] using h)
    omega

/-- The only sign premise here is exactly the actual weight sign theorem;
roughness of the source itself is not assumed to have been proved. -/
theorem integerWeight_nonpos_of_rough_squarefree_weight_sign (n : ℕ) (hn : 1 < n)
    (hrough : AllPrimeFactorsRough n) (hsq : Squarefree n)
    (hcoag : CoagulationRegion (logVector n n)) (hcomposite : ¬ n.Prime)
    (hsign : ∀ U : List ℝ, WeightH U → indexSubsetSum U ≤ 0) :
    integerWeight n ≤ 0 := by
  rw [integerWeight_eq_indexSubsetSum_of_rough_squarefree n hn hrough hsq]
  exact hsign _ (logVector_weightH_of_rough_composite n hn hrough hcoag hcomposite)

end GoldbachChowla
