import GoldbachChowla.Assembly.ActualObjects
import GoldbachChowla.Source.NormalizationBridge
import Mathlib.Tactic

/-!
The six literal arithmetic payments and their complete signed remainder.
No analytic upper bound on these payments or on their remainder is asserted
in this file. The original source, strict divisor cutoff, shell and unit
projection are retained.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.RemainderClosure

def partnerKernel (K m : ℕ) : ℝ :=
  -muR m * ∑ d ∈ m.divisors, if d < K then muR d * Real.log d else 0

def partnerTailKernel (K m : ℕ) : ℝ :=
  muR m * ∑ d ∈ m.divisors, if K ≤ d then muR d * Real.log d else 0

/-- The exact global head/tail relation includes the prime detector.
It also covers nonsquarefree partners without deleting any correction. -/
theorem partnerKernel_eq_tail_sub_primeWeight (K m : ℕ) :
    partnerKernel K m = partnerTailKernel K m - primeWeight m := by
  have hsplit := Finset.sum_filter_add_sum_filter_not m.divisors
    (fun d => d < K) (fun d => muR d * Real.log d)
  simp only [Finset.sum_filter, not_lt] at hsplit
  unfold partnerKernel partnerTailKernel
  calc
    _ = muR m * (∑ d ∈ m.divisors, if K ≤ d then muR d * Real.log d else 0) -
        muR m * ((∑ d ∈ m.divisors, if d < K then muR d * Real.log d else 0) +
          ∑ d ∈ m.divisors, if K ≤ d then muR d * Real.log d else 0) := by ring
    _ = _ := by rw [hsplit, prime_detector]

theorem partnerKernel_eq_tail_of_not_prime (K m : ℕ) (hm : ¬ m.Prime) :
    partnerKernel K m = partnerTailKernel K m := by
  simpa [primeWeight, hm] using partnerKernel_eq_tail_sub_primeWeight K m

def actualPrimeSource (s : Shell) (N n : ℕ) : ℝ :=
  if n.Coprime N then (if shellMem s N n then primeWeight n else 0) else 0

def actualCompositeLoss (s : Shell) (N n : ℕ) : ℝ :=
  actualPrimeSource s N n - actualSource s N n

theorem actualCompositeLoss_nonneg (s : Shell) (N n : ℕ) :
    0 ≤ actualCompositeLoss s N n := by
  unfold actualCompositeLoss
  by_cases hu : n.Coprime N
  · apply sub_nonneg.mpr
    rw [actualPrimeSource, ite_eq_left hu]
    exact actualSource_minorant s N n
  · simp [actualPrimeSource, hu,
      actualSource_eq_zero_of_not_coprime s N n hu]

def partnerDomain (s : Shell) (N : ℕ) : Finset ℕ :=
  (Finset.Ico 1 N).filter (fun m => shellMem s N (N-m) ∧ m.Coprime N)

def partnerRank (k m : ℕ) : Prop := Squarefree m ∧ m.primeFactors.card = k

theorem partnerRank_not_prime (k m : ℕ) (hk : k ≠ 1) (h : partnerRank k m) :
    ¬ m.Prime := by
  intro hp
  have hc := h.2
  rw [hp.primeFactors, Finset.card_singleton] at hc
  exact hk hc.symm

theorem partnerRank_kernel_eq_tail (K k m : ℕ) (hk : k ≠ 1) (h : partnerRank k m) :
    partnerKernel K m = partnerTailKernel K m :=
  partnerKernel_eq_tail_of_not_prime K m (partnerRank_not_prime k m hk h)

def allPartnerPrimesAbove (β : ℝ) (m : ℕ) : Prop :=
  ∀ ell ∈ m.primeFactors, (m : ℝ)^β ≤ (ell : ℝ)

def largestPartnerPrime (m : ℕ) : ℕ := m.primeFactors.sup id

def paymentRank (i : Fin 6) : ℕ :=
  match i.val with
  | 0 => 3
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | _ => 2

def paymentExtra (i : Fin 6) (N K m : ℕ) : Prop :=
  match i.val with
  | 0 => allPartnerPrimesAbove (8/25) m
  | 1 => allPartnerPrimesAbove (11/50) m
  | 2 => allPartnerPrimesAbove (1/6) m
  | 3 => allPartnerPrimesAbove (2/15) m
  | 4 => (m.minFac : ℝ) ≤ (N : ℝ)^(1/64 : ℝ) ∧ K ≤ largestPartnerPrime m
  | _ => largestPartnerPrime m < K

def paymentMask (i : Fin 6) (N K m : ℕ) : Prop :=
  partnerRank (paymentRank i) m ∧ paymentExtra i N K m

/-- The four different partner ranks and the strict/open semiprime split
make the six supports disjoint before any analytic estimate is used. -/
theorem paymentMask_disjoint (i j : Fin 6) (hij : i ≠ j) (N K m : ℕ)
    (hi : paymentMask i N K m) : ¬ paymentMask j N K m := by
  intro hj
  have hri := hi.1.2
  have hrj := hj.1.2
  have hei := hi.2
  have hej := hj.2
  fin_cases i <;> fin_cases j <;>
    simp [paymentRank, paymentExtra] at hri hrj hei hej hij <;> omega

def signedPartnerEntry (s : Shell) (p : FixedParameters) (N m : ℕ) : ℝ :=
  actualSource s N (N-m) * partnerKernel (cutoff p.cutoffPow N) m / Real.log N

/-- A finite cutoff identity. The endpoint `d = K` is excluded on both sides. -/
private theorem truncated_divisor_set (K m : ℕ) (hm : m ≠ 0) :
    (Finset.Ico 1 K).filter (fun d => d ∣ m) =
      m.divisors.filter (fun d => d < K) := by
  ext d
  simp only [Finset.mem_filter, Finset.mem_Ico, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, hdK⟩, hdm⟩
    exact ⟨⟨hdm, hm⟩, hdK⟩
  · rintro ⟨⟨hdm, _⟩, hdK⟩
    have hdpos := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hdm, hm⟩)
    exact ⟨⟨hdpos, hdK⟩, hdm⟩

/-- Interchanging the original finite modulus and source sums gives the
literal truncated divisor kernel; no squarefree or analytic premise is used. -/
private theorem rawSmall_eq_source_kernel (s : Shell) (K N : ℕ) :
    rawSmall (actualSource s) K N =
      ∑ n ∈ Finset.Ico 1 N, -(actualSource s N n * partnerKernel K (N-n)) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 K)
    (fun k => k.Coprime N) (rawRow (actualSource s) N)
  have hraw : rawSmall (actualSource s) K N =
      ∑ k ∈ Finset.Ico 1 K, rawRow (actualSource s) N k := by
    change rawSmall (actualSource s) K N + nonunitSmall (actualSource s) K N = _ at hsplit
    rw [nonunitSmall_eq_zero _ (actualSource_unitSupport s), add_zero] at hsplit
    exact hsplit
  rw [hraw]
  unfold rawRow hit
  simp_rw [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  have hnm : N-n ≠ 0 := by have := (Finset.mem_Ico.mp hn).2; omega
  calc
    _ = ∑ k ∈ (Finset.Ico 1 K).filter (fun k => k ∣ N-n),
        muR k * Real.log k * (actualSource s N n * muR (N-n)) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k ∣ N-n <;> simp [hk]
    _ = ∑ k ∈ (N-n).divisors.filter (fun k => k < K),
        muR k * Real.log k * (actualSource s N n * muR (N-n)) := by
      rw [truncated_divisor_set K (N-n) hnm]
    _ = -(actualSource s N n * partnerKernel K (N-n)) := by
      rw [Finset.sum_filter]
      unfold partnerKernel
      rw [Finset.mul_sum, Finset.mul_sum]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k < K <;> simp [hk]; ring

/-- Reflection `n ↦ N-n` retains exactly the finite source interval. -/
private theorem source_kernel_reflect (s : Shell) (K N : ℕ) :
    (∑ n ∈ Finset.Ico 1 N, actualSource s N n * partnerKernel K (N-n)) =
      ∑ m ∈ Finset.Ico 1 N, actualSource s N (N-m) * partnerKernel K m := by
  apply Finset.sum_bij (fun n _ => N-n)
  · intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Ico.mp hn
    exact Finset.mem_Ico.mpr (by omega)
  · intro a ha b hb hab
    have := (Finset.mem_Ico.mp ha).2
    have := (Finset.mem_Ico.mp hb).2
    omega
  · intro m hm
    obtain ⟨hm1, hmN⟩ := Finset.mem_Ico.mp hm
    exact ⟨N-m, Finset.mem_Ico.mpr (by omega), by omega⟩
  · intro n hn
    have := (Finset.mem_Ico.mp hn).2
    congr 2; omega

private theorem partner_sum_domain (s : Shell) (K N : ℕ) :
    (∑ m ∈ Finset.Ico 1 N, actualSource s N (N-m) * partnerKernel K m) =
      ∑ m ∈ partnerDomain s N, actualSource s N (N-m) * partnerKernel K m := by
  unfold partnerDomain
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases h : shellMem s N (N-m) ∧ m.Coprime N
  · simp [h]
  · have hsource : actualSource s N (N-m) = 0 := by
      by_cases hs : shellMem s N (N-m)
      · have hmunit : ¬ m.Coprime N := by tauto
        have hnunit : ¬ (N-m).Coprime N := by
          simpa only [Nat.coprime_self_sub_left (Finset.mem_Ico.mp hm).2.le] using hmunit
        exact actualSource_eq_zero_of_not_coprime s N (N-m) hnunit
      · exact actualSource_eq_zero_of_not_shell s N (N-m) hs
    simp [h, hsource]

/-- The full arithmetic bridge from the original centered finite ledger.
The single displayed center correction remains outside the partner sum. -/
theorem actualCore_eq_partnerSum_add_center (s : Shell) (p : FixedParameters) (N : ℕ) :
    actualCore s p N = (∑ m ∈ partnerDomain s N, signedPartnerEntry s p N m) +
      ((singularSeries N + centerCoefficient (cutoff p.cutoffPow N) N) *
        center (actualSource s) N) / Real.log N := by
  rw [actualCore, completeCore_raw, rawSmall_eq_source_kernel,
    Finset.sum_neg_distrib, neg_neg, source_kernel_reflect, partner_sum_domain]
  rw [Finset.sum_div]
  rfl

def negativeSourceCostEntry (s : Shell) (p : FixedParameters) (N m : ℕ) : ℝ :=
  actualCompositeLoss s N (N-m) * max (-partnerKernel (cutoff p.cutoffPow N) m) 0 /
    Real.log N

/-- Slots 0 and 1 remove only the negative-source positive cost.
Slots 2--5 remove their entire original signed contributions. -/
def actualPayment (s : Shell) (p : FixedParameters) (i : Fin 6) (N : ℕ) : ℝ :=
  ∑ m ∈ partnerDomain s N, if paymentMask i N (cutoff p.cutoffPow N) m then
    (if i.val < 2 then negativeSourceCostEntry s p N m else signedPartnerEntry s p N m)
    else 0

def actualPaidSix (s : Shell) (p : FixedParameters) (N : ℕ) : ℝ :=
  ∑ i : Fin 6, actualPayment s p i N

def actualSixRemainder (s : Shell) (p : FixedParameters) (N : ℕ) : ℝ :=
  actualCore s p N - actualPaidSix s p N

theorem actualCore_eq_sixRemainder_add_paid (s : Shell) (p : FixedParameters) (N : ℕ) :
    actualCore s p N = actualSixRemainder s p N + actualPaidSix s p N := by
  unfold actualSixRemainder
  ring

/-- A further region is removed as an actual signed sum, not as a price.
Callers must justify its disjointness when reusing separate payment bounds. -/
def actualAdditionalPartnerSum (s : Shell) (p : FixedParameters)
    (region : ℕ → ℕ → Prop) (N : ℕ) : ℝ :=
  ∑ m ∈ partnerDomain s N, if region N m then signedPartnerEntry s p N m else 0

def actualRemainderAfter (s : Shell) (p : FixedParameters)
    (region5 region6 : ℕ → ℕ → Prop) (N : ℕ) : ℝ :=
  actualSixRemainder s p N - actualAdditionalPartnerSum s p region5 N -
    actualAdditionalPartnerSum s p region6 N

theorem actualSixRemainder_eq_after_add_regions (s : Shell) (p : FixedParameters)
    (region5 region6 : ℕ → ℕ → Prop) (N : ℕ) :
    actualSixRemainder s p N = actualRemainderAfter s p region5 region6 N +
      actualAdditionalPartnerSum s p region5 N + actualAdditionalPartnerSum s p region6 N := by
  unfold actualRemainderAfter
  ring

/-- The narrow five-prime family, explicitly intersected with the six
unpaid masks. The order puts both selected primes in the displayed window. -/
def F5Region (p : FixedParameters) (N m : ℕ) : Prop :=
  partnerRank 5 m ∧
    (∃ ell1 ell2 : ℕ, ell1 ∈ m.primeFactors ∧ ell2 ∈ m.primeFactors ∧
      ell1 < ell2 ∧ (N : ℝ)^(74/100000 : ℝ) ≤ (ell1 : ℝ) ∧
      (ell2 : ℝ) ≤ (N : ℝ)^(76/100000 : ℝ) ∧
      ∀ ell ∈ m.primeFactors, ell ≠ ell1 → ell ≠ ell2 →
        (N : ℝ)^(1/100 : ℝ) < (ell : ℝ)) ∧
    ∀ i : Fin 6, ¬ paymentMask i N (cutoff p.cutoffPow N) m

/-- The whole two-small-prime six-prime family. The lower endpoint 3
excludes the prime 2, and all other primes exceed the original N^.01 guard. -/
def F6Region (p : FixedParameters) (N m : ℕ) : Prop :=
  partnerRank 6 m ∧
    (∃ ell1 ell2 : ℕ, ell1 ∈ m.primeFactors ∧ ell2 ∈ m.primeFactors ∧
      3 ≤ ell1 ∧ ell1 < ell2 ∧ (ell2 : ℝ) ≤ (N : ℝ)^(1/1000 : ℝ) ∧
      ∀ ell ∈ m.primeFactors, ell ≠ ell1 → ell ≠ ell2 →
        (N : ℝ)^(1/100 : ℝ) < (ell : ℝ)) ∧
    ∀ i : Fin 6, ¬ paymentMask i N (cutoff p.cutoffPow N) m

theorem F5Region_unpaid (p : FixedParameters) (N m : ℕ) (h : F5Region p N m)
    (i : Fin 6) : ¬ paymentMask i N (cutoff p.cutoffPow N) m := h.2.2 i

theorem F6Region_unpaid (p : FixedParameters) (N m : ℕ) (h : F6Region p N m)
    (i : Fin 6) : ¬ paymentMask i N (cutoff p.cutoffPow N) m := h.2.2 i

theorem F5Region_F6Region_disjoint (p : FixedParameters) (N m : ℕ)
    (h5 : F5Region p N m) : ¬ F6Region p N m := by
  intro h6
  have hcard5 := h5.1.2
  have hcard6 := h6.1.2
  omega

def actualF5PartnerSum (s : Shell) (p : FixedParameters) (N : ℕ) : ℝ :=
  actualAdditionalPartnerSum s p (F5Region p) N

def actualF6PartnerSum (s : Shell) (p : FixedParameters) (N : ℕ) : ℝ :=
  actualAdditionalPartnerSum s p (F6Region p) N

def actualF5F6Remainder (s : Shell) (p : FixedParameters) (N : ℕ) : ℝ :=
  actualRemainderAfter s p (F5Region p) (F6Region p) N

/-- The adjoining three-prime strip removes only its whole negative-source
positive cost, with the original partner-relative roughness thresholds. -/
def D3StripRegion (m : ℕ) : Prop :=
  partnerRank 3 m ∧ allPartnerPrimesAbove (319/1000) m ∧
    ¬ allPartnerPrimesAbove (8/25) m

theorem D3StripRegion_unpaid (i : Fin 6) (N K m : ℕ) (h : D3StripRegion m) :
    ¬ paymentMask i N K m := by
  intro hi
  have hcard := h.1.2
  have hicard := hi.1.2
  fin_cases i
  · exact h.2.2 hi.2
  all_goals simp [paymentRank] at hicard; omega

def actualD3StripPayment (s : Shell) (p : FixedParameters) (N : ℕ) : ℝ :=
  ∑ m ∈ partnerDomain s N, if D3StripRegion m then negativeSourceCostEntry s p N m else 0

def actualAfterF5F6D3StripRemainder (s : Shell) (p : FixedParameters) (N : ℕ) : ℝ :=
  actualF5F6Remainder s p N - actualD3StripPayment s p N

theorem actualF5F6Remainder_eq_after_add_D3Strip
    (s : Shell) (p : FixedParameters) (N : ℕ) :
    actualF5F6Remainder s p N = actualAfterF5F6D3StripRemainder s p N +
      actualD3StripPayment s p N := by
  unfold actualAfterF5F6D3StripRemainder
  ring

end GoldbachChowla.RemainderClosure
