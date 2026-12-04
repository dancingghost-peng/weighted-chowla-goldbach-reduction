import GoldbachChowla.Analytic.PrimeMertensSecond
import GoldbachChowla.Analytic.PrimeFactorCardBound
import Mathlib.Tactic

/-! Uniform bounds for the prime divisors of the actual target N. These
estimates are used in absolute Euler moments of the correction kernel. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.PublicSupplement.Fractional
open GoldbachChowla.PrimeHarmonic

theorem primeFactors_log_sum_le {N : ℕ} (hN : N≠0) :
    (∑ p∈N.primeFactors,Real.log p)≤Real.log N := by
  have hprodpos : (0 : ℝ)<∏ p∈N.primeFactors,(p : ℝ) :=
    Finset.prod_pos (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
  have hprod := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd N)
  have hprodR : (∏ p∈N.primeFactors,(p : ℝ))≤N := by
    simpa only [Nat.cast_prod] using (show ((∏ p∈N.primeFactors,p : ℕ) : ℝ)≤N by
      exact_mod_cast hprod)
  rw [← Real.log_prod (fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  exact Real.log_le_log hprodpos hprodR

theorem primeFactors_reciprocal_cut_bound {N : ℕ} (hN : N≠0)
    {T : ℝ} (hT : 0<T) :
    (∑ p∈N.primeFactors,1/(p : ℝ))≤
      primeReciprocalSum ⌊T⌋₊+Real.log N/(T*Real.log 2) := by
  let S : Finset ℕ := N.primeFactors.filter (fun p : ℕ => (p : ℝ)≤T)
  let B : Finset ℕ := N.primeFactors.filter (fun p : ℕ => ¬(p : ℝ)≤T)
  have hsplit : (∑ p∈N.primeFactors,1/(p : ℝ))=
      (∑ p∈S,1/(p : ℝ))+(∑ p∈B,1/(p : ℝ)) := by
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hsmall : (∑ p∈S,1/(p : ℝ))≤primeReciprocalSum ⌊T⌋₊ := by
    unfold primeReciprocalSum
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hp,hpT⟩ := Finset.mem_filter.mp hp
      exact mem_primesUpTo.mpr ⟨Nat.prime_of_mem_primeFactors hp,Nat.le_floor hpT⟩
    · intro p hp hnot
      positivity
  have hlarge : (∑ p∈B,1/(p : ℝ))≤(N.primeFactors.card : ℝ)/T := by
    calc
      _ ≤∑ _p∈B,1/T := by
        apply Finset.sum_le_sum
        intro p hp
        have hpT := (Finset.mem_filter.mp hp).2
        exact one_div_le_one_div_of_le hT (le_of_lt (lt_of_not_ge hpT))
      _ =(B.card : ℝ)/T := by simp [div_eq_mul_inv]
      _ ≤_ := div_le_div_of_nonneg_right
        (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hT.le
  have hcard := GoldbachChowla.primeFactors_card_le_log hN
  rw [hsplit]
  calc
    _ ≤primeReciprocalSum ⌊T⌋₊+(N.primeFactors.card : ℝ)/T := add_le_add hsmall hlarge
    _ ≤_ := by
      have hh := div_le_div_of_nonneg_right hcard hT.le
      rw [div_div] at hh
      simpa [mul_comm] using add_le_add_left hh (primeReciprocalSum ⌊T⌋₊)

theorem primeFactors_log_reciprocal_cut_bound {N : ℕ} (hN : N≠0)
    {T : ℝ} (hT : 0<T) :
    (∑ p∈N.primeFactors,Real.log p/(p : ℝ))≤
      primeLogReciprocal T+Real.log N/T := by
  let S : Finset ℕ := N.primeFactors.filter (fun p : ℕ => (p : ℝ)≤T)
  let B : Finset ℕ := N.primeFactors.filter (fun p : ℕ => ¬(p : ℝ)≤T)
  have hsplit : (∑ p∈N.primeFactors,Real.log p/(p : ℝ))=
      (∑ p∈S,Real.log p/(p : ℝ))+(∑ p∈B,Real.log p/(p : ℝ)) := by
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hsmall : (∑ p∈S,Real.log p/(p : ℝ))≤primeLogReciprocal T := by
    unfold primeLogReciprocal
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hp,hpT⟩ := Finset.mem_filter.mp hp
      exact mem_primesUpTo.mpr ⟨Nat.prime_of_mem_primeFactors hp,Nat.le_floor hpT⟩
    · intro p hp hnot
      exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hlarge : (∑ p∈B,Real.log p/(p : ℝ))≤Real.log N/T := by
    calc
      _ ≤∑ p∈B,Real.log p/T := by
        apply Finset.sum_le_sum
        intro p hp
        have hpT := (Finset.mem_filter.mp hp).2
        exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg _) hT (le_of_lt (lt_of_not_ge hpT))
      _ =(∑ p∈B,Real.log p)/T := (Finset.sum_div _ _ _).symm
      _ ≤(∑ p∈N.primeFactors,Real.log p)/T := by
        apply div_le_div_of_nonneg_right _ hT.le
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun p hp hnot => Real.log_natCast_nonneg p)
      _ ≤_ := div_le_div_of_nonneg_right (primeFactors_log_sum_le hN) hT.le
  rw [hsplit]
  exact add_le_add hsmall hlarge

theorem primeFactors_mertens_cut_bounds :
    ∃ C : ℝ,0<C ∧ ∀ N : ℕ,N≠0 → ∀ T : ℝ,2≤T →
      (∑ p∈N.primeFactors,1/(p : ℝ))≤
        Real.log (Real.log T)+C+Real.log N/(T*Real.log 2) ∧
      (∑ p∈N.primeFactors,Real.log p/(p : ℝ))≤
        Real.log T+C+Real.log N/T := by
  obtain ⟨C₁,hC₁,hm₁⟩ := mertensFirst
  obtain ⟨C₂,hC₂,hm₂⟩ := mertensSecond
  let C := C₁+|mertensSecondConstant|+C₂/Real.log 2+1
  have hl2 : 0<Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro N hN T hT
  have hTpos : 0<T := by linarith
  have hlogT : Real.log 2≤Real.log T := Real.log_le_log (by norm_num) hT
  have hrec := (abs_le.mp (hm₂ T hT)).2
  have hlog := (abs_le.mp (hm₁ T hT)).2
  change primeLogReciprocal T-Real.log T≤C₁ at hlog
  have hdiv : C₂/Real.log T≤C₂/Real.log 2 :=
    div_le_div_of_nonneg_left hC₂.le hl2 hlogT
  constructor
  · apply (primeFactors_reciprocal_cut_bound hN hTpos).trans
    have hB : mertensSecondConstant≤|mertensSecondConstant| := le_abs_self _
    dsimp [C]
    linarith
  · apply (primeFactors_log_reciprocal_cut_bound hN hTpos).trans
    dsimp [C]
    have hdivpos : 0≤C₂/Real.log 2 := by positivity
    have hBpos := abs_nonneg mertensSecondConstant
    linarith

theorem prime_reciprocal_product_le_exp_sum (S : Finset ℕ) :
    (∏ p∈S,(1+1/(p : ℝ)))≤Real.exp (∑ p∈S,1/(p : ℝ)) := by
  calc
    _ ≤∏ p∈S,Real.exp (1/(p : ℝ)) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        positivity
      · intro p hp
        simpa only [add_comm] using Real.add_one_le_exp (1/(p : ℝ))
    _ =_ := (Real.exp_sum _ _).symm

theorem primeFactors_uniform_loglog_bounds :
    ∃ C : ℝ,0<C ∧ ∀ N : ℕ,N≠0 → 2≤Real.log N →
      (∏ p∈N.primeFactors,(1+1/(p : ℝ)))≤C*Real.log (Real.log N) ∧
      (∑ p∈N.primeFactors,Real.log p/(p : ℝ))≤Real.log (Real.log N)+C := by
  obtain ⟨D,hD,hm⟩ := primeFactors_mertens_cut_bounds
  let K := Real.exp (D+1/Real.log 2)
  refine ⟨K+D+1,by dsimp [K]; positivity,?_⟩
  intro N hN hL
  have hLpos : 0<Real.log N := by linarith
  have hllpos : 0<Real.log (Real.log N) := Real.log_pos (by linarith)
  have h := hm N hN (Real.log N) hL
  have heq : Real.log N/(Real.log N*Real.log 2)=1/Real.log 2 := by
    field_simp [hLpos.ne']
  have hprod : (∏ p∈N.primeFactors,(1+1/(p : ℝ)))≤K*Real.log (Real.log N) := by
    apply (prime_reciprocal_product_le_exp_sum _).trans
    calc
      _ ≤Real.exp (Real.log (Real.log (Real.log N))+D+1/Real.log 2) :=
        Real.exp_le_exp.mpr (by simpa only [heq] using h.1)
      _ =K*Real.log (Real.log N) := by
        rw [show Real.log (Real.log (Real.log N))+D+1/Real.log 2=
          (D+1/Real.log 2)+Real.log (Real.log (Real.log N)) by ring,
          Real.exp_add,Real.exp_log hllpos]
  constructor
  · apply hprod.trans
    exact mul_le_mul_of_nonneg_right (by linarith) hllpos.le
  · have hlog := h.2
    rw [div_self hLpos.ne'] at hlog
    have hK : 0<K := Real.exp_pos _
    linarith

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.primeFactors_uniform_loglog_bounds
