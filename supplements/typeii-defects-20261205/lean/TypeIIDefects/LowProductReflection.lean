import TypeIIDefects.LowProductBV

/-! Exact reflection of the complete low-product quotient into actual-source
progressions. All centers are literal finite full-source centers; no low-strip
smallness, model replacement, or progression estimate is assumed here. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.TypeIIDefects

@[simp] theorem lowProductCoefficient_one (U V : ℕ) :
    lowProductCoefficient U V 1 = 0 := by
  simp [lowProductCoefficient]

/-- The hyperbola free factor is exactly the progression variable.
Natural subtraction is inverted only at nonzero actual-source samples. -/
theorem lowProduct_hyperbola_row_eq_progression (s : Shell) (N p r : ℕ)
    (hp : 0 < p) (hr : 2 ≤ r) :
    (∑ w ∈ Finset.Icc 1 ((N / p) / r),
      actualSource s N (N-p*r*w) / Real.log ((r*w : ℕ) : ℝ)) =
      actualWeightedProgression s N (p*r) (N-2*p) (lowProductLogWeight N p) := by
  unfold actualWeightedProgression
  apply Finset.sum_bij_ne_zero (i := fun w _ _ => N-p*r*w)
  · intro w hw hfw
    have hF : actualSource s N (N-p*r*w) ≠ 0 := by
      intro hz
      exact hfw (by rw [hz, zero_div])
    have hn := actualSource_nonzero_gt_one s N (N-p*r*w) hF
    have hprod : p*r*w ≤ N := (Nat.sub_pos_iff_lt.mp (by omega : 0 < N-p*r*w)).le
    have hwpos := (Finset.mem_Icc.mp hw).1
    have hrw : 2 ≤ r*w := hr.trans (Nat.le_mul_of_pos_right r hwpos)
    have htwo : 2*p ≤ p*r*w := by
      simpa only [Nat.mul_assoc, Nat.mul_comm 2 p] using Nat.mul_le_mul_left p hrw
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le_sub_left htwo N⟩
    · rw [Nat.sub_sub_self hprod]
      exact dvd_mul_right (p*r) w
  · intro w hw hfw v hv hfv heq
    have hF (a : ℕ) (ha : actualSource s N (N-p*r*a) /
        Real.log ((r*a : ℕ) : ℝ) ≠ 0) : p*r*a ≤ N := by
      have hFa : actualSource s N (N-p*r*a) ≠ 0 := by
        intro hz
        exact ha (by rw [hz, zero_div])
      have hn := actualSource_nonzero_gt_one s N (N-p*r*a) hFa
      exact (Nat.sub_pos_iff_lt.mp (by omega : 0 < N-p*r*a)).le
    have h := congrArg (fun n : ℕ => N-n) heq
    rw [Nat.sub_sub_self (hF w hfw), Nat.sub_sub_self (hF v hfv)] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp (by omega : 0 < r)) h
  · intro n hn hgn
    obtain ⟨hnI, hdiv⟩ := Finset.mem_filter.mp hn
    have hnpos := (Finset.mem_Icc.mp hnI).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hnI).2.trans (Nat.sub_le _ _)
    have hdiff : 0 < N-n := by
      have hnY := (Finset.mem_Icc.mp hnI).2
      omega
    have hprpos : 0 < p*r := Nat.mul_pos hp (by omega)
    let w := (N-n)/(p*r)
    have hwpos : 0 < w := Nat.div_pos (Nat.le_of_dvd hdiff hdiv) hprpos
    have hwupper : w ≤ (N/p)/r := by
      rw [Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_right (Nat.sub_le N n)
    have hw : w ∈ Finset.Icc 1 ((N/p)/r) := Finset.mem_Icc.mpr ⟨hwpos, hwupper⟩
    have hprod : p*r*w = N-n := Nat.mul_div_cancel' hdiv
    have himage : N-p*r*w = n := by rw [hprod, Nat.sub_sub_self hnN]
    have hterm : actualSource s N (N-p*r*w) / Real.log ((r*w : ℕ) : ℝ) =
        actualSource s N n * lowProductLogWeight N p n := by
      rw [← actualSource_logWeight_reflection s N p r w hp, himage]
    exact ⟨w, hw, by rw [hterm]; exact hgn, himage⟩
  · intro w hw hfw
    exact (actualSource_logWeight_reflection s N p r w hp).symm

/-- A nonunit reflected modulus has no nonzero original-source sample.
This assertion concerns the actual progression, before taking any center. -/
theorem actualWeightedProgression_zero_of_not_unit (s : Shell) (N q Y : ℕ)
    (w : ℕ → ℝ) (hYN : Y ≤ N) (hunit : ¬ q.Coprime N) :
    actualWeightedProgression s N q Y w = 0 := by
  unfold actualWeightedProgression
  apply Finset.sum_eq_zero
  intro n hn
  obtain ⟨hnI, hdiv⟩ := Finset.mem_filter.mp hn
  have hF : actualSource s N n = 0 := by
    by_contra hne
    have hnN : n ≤ N := (Finset.mem_Icc.mp hnI).2.trans hYN
    have hcop := (actualSource_support s N n hne).2.1
    have hdiff := (Nat.coprime_self_sub_left hnN).mpr hcop
    exact hunit (hdiff.of_dvd_left hdiv)
  rw [hF, zero_mul]

/-- Exact canonical complete-quotient reflection. The outer cutoff is literal;
the only range premise permits replacing min(R,N/p) by R. -/
theorem sum_lowProductDivisorActualSum_eq_progression (s : Shell)
    (N p U V R : ℕ) (hp : 0 < p) (hR : R ≤ N/p) :
    (∑ q ∈ Finset.Icc 1 (N/p), lowProductDivisorActualSum s N p U V R q) =
      ∑ r ∈ Finset.Icc 1 R, if (p*r).Coprime N then lowProductCoefficient U V r *
        actualWeightedProgression s N (p*r) (N-2*p) (lowProductLogWeight N p)
      else 0 := by
  rw [sum_lowProductDivisorActualSum_eq_hyperbola]
  have hset : (Finset.Icc 1 (N/p)).filter (fun r => r ≤ R) = Finset.Icc 1 R := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [← Finset.sum_filter, hset]
  apply Finset.sum_congr rfl
  intro r hrmem
  by_cases hrone : r = 1
  · subst r
    simp
  · have hr : 2 ≤ r := by have := (Finset.mem_Icc.mp hrmem).1; omega
    rw [lowProduct_hyperbola_row_eq_progression s N p r hp hr]
    by_cases hunit : (p*r).Coprime N
    · simp only [ite_eq_left hunit]
    · rw [ite_eq_right hunit, actualWeightedProgression_zero_of_not_unit s N (p*r)
        (N-2*p) (lowProductLogWeight N p) (Nat.sub_le _ _) hunit, mul_zero]

def actualLowCompleteQuotientBox (s : Shell) (N U V R : ℕ) (ps : Finset ℕ) : ℝ :=
  ∑ p ∈ ps, (Real.log (p : ℝ)/Real.log (N : ℝ)) *
    (∑ q ∈ Finset.Icc 1 (N/p), lowProductDivisorActualSum s N p U V R q)

def actualLowProgressionCenterSum (s : Shell) (N U V R : ℕ) (ps : Finset ℕ) : ℝ :=
  ∑ p ∈ ps, (Real.log (p : ℝ)/Real.log (N : ℝ)) *
    ∑ r ∈ Finset.Icc 1 R, if (p*r).Coprime N then lowProductCoefficient U V r *
      actualWeightedProgressionCenter s N (p*r) (N-2*p) (lowProductLogWeight N p)
    else 0

/-- The complete original low-product sum equals its exact full-source center
plus the actual progression defect already controlled by ordinary BV. -/
theorem actualLowCompleteQuotientBox_eq_center_add_defect (s : Shell)
    (N U V R : ℕ) (ps : Finset ℕ)
    (hp : ∀ p ∈ ps, 0 < p) (hR : ∀ p ∈ ps, R ≤ N/p) :
    actualLowCompleteQuotientBox s N U V R ps =
      actualLowProgressionCenterSum s N U V R ps +
        actualLowProgressionDefectSum s N U V R ps := by
  unfold actualLowCompleteQuotientBox actualLowProgressionCenterSum
    actualLowProgressionDefectSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hpMem
  rw [sum_lowProductDivisorActualSum_eq_progression s N p U V R (hp p hpMem) (hR p hpMem)]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  split_ifs <;> ring

/-- On the original shell, the cutoff Y=N-2p contains every source point
as soon as the displayed elementary shell-separation inequality holds. -/
theorem actualSource_nonzero_le_lowProduct_endpoint (s : Shell) (N p n : ℕ)
    (hcut : (2*p : ℝ) ≤ (1-s.right)*N)
    (hF : actualSource s N n ≠ 0) : n ≤ N-2*p := by
  have hn := (actualSource_support s N n hF).1.2
  have hnat : n+2*p ≤ N := by
    have hreal : (n : ℝ)+(2*p : ℝ) ≤ N := by nlinarith
    exact_mod_cast hreal
  omega

/-- Samples beyond the complete natural quotient have zero original source. -/
theorem lowProductRawTypeIIEntry_zero_of_quotient_lt (s : Shell)
    (N p V R d v : ℕ) (hp : 0 < p) (hQ : N/p < d*v) :
    lowProductRawTypeIIEntry s N p V R d v = 0 := by
  have hh := (Nat.div_lt_iff_lt_mul hp).mp hQ
  have hprod : N ≤ p*d*v := by
    simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hh.le
  have hzero : actualSource s N 0 = 0 :=
    actualSource_eq_zero_outside_range s N 0 (by simp)
  simp only [lowProductRawTypeIIEntry, Nat.sub_eq_zero_of_le hprod, hzero, mul_zero]

/-- The complete divisor quotient is precisely the original low-product
integer kernel on its canonical complete rectangle. The extension in v is
paid by actual-source vanishing, not by any assertion for a partial box. -/
theorem sum_lowProductDivisorActualSum_eq_canonical_inner (s : Shell)
    (N p U V R : ℕ) (hp : 0 < p) :
    (∑ q ∈ Finset.Icc 1 (N/p), lowProductDivisorActualSum s N p U V R q) =
      lowProductSignedTypeIIInner s N p V R
        (Finset.Icc (U+1) (N/p)) (Finset.Icc 1 (N/p)) := by
  let Q := N/p
  have hset : (Finset.Icc 1 Q).filter (fun d => U < d) = Finset.Icc (U+1) Q := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  calc
    _ = ∑ d ∈ Finset.Icc 1 Q, ∑ v ∈ Finset.Icc 1 (Q/d),
        if U < d then muR d*lowProductRawTypeIIEntry s N p V R d v else 0 := by
      unfold lowProductDivisorActualSum
      exact sum_Icc_divisors_eq_hyperbola Q (fun d v =>
        if U < d then muR d*lowProductRawTypeIIEntry s N p V R d v else 0)
    _ = ∑ d ∈ Finset.Icc 1 Q, if U < d then
        (∑ v ∈ Finset.Icc 1 Q, muR d*lowProductRawTypeIIEntry s N p V R d v) else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hU : U < d
      · simp only [ite_eq_left hU]
        apply Finset.sum_subset
        · intro v hv
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hv).1,
            (Finset.mem_Icc.mp hv).2.trans (Nat.div_le_self _ _)⟩
        · intro v hv hvnot
          have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
          have hvpos := (Finset.mem_Icc.mp hv).1
          have hvlarge : Q/d < v := by
            simp only [Finset.mem_Icc, not_and_or, not_le] at hvnot
            omega
          have hQ : Q < d*v := by
            simpa only [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hdpos).mp hvlarge
          rw [lowProductRawTypeIIEntry_zero_of_quotient_lt s N p V R d v hp hQ, mul_zero]
      · simp [hU]
    _ = ∑ d ∈ Finset.Icc (U+1) Q, ∑ v ∈ Finset.Icc 1 Q,
        muR d*lowProductRawTypeIIEntry s N p V R d v := by
      rw [← Finset.sum_filter, hset]
    _ = _ := by
      simp only [lowProductSignedTypeIIInner, TypeIIBox, Finset.product_eq_sprod,
        Finset.sum_product, Q]

theorem actualLowCompleteQuotientBox_eq_canonical_original (s : Shell)
    (N U V R : ℕ) (ps : Finset ℕ) (hp : ∀ p ∈ ps, 0 < p) :
    actualLowCompleteQuotientBox s N U V R ps =
      ∑ p ∈ ps, (Real.log (p : ℝ)/Real.log (N : ℝ)) *
        lowProductSignedTypeIIInner s N p V R
          (Finset.Icc (U+1) (N/p)) (Finset.Icc 1 (N/p)) := by
  unfold actualLowCompleteQuotientBox
  apply Finset.sum_congr rfl
  intro p hpMem
  rw [sum_lowProductDivisorActualSum_eq_canonical_inner s N p U V R (hp p hpMem)]

/-- Under shell separation, the exact center numerator includes every actual
source point. No model or asymptotic density replaces that numerator. -/
theorem actualLowProgressionCenter_full_source (s : Shell) (N p q : ℕ)
    (hcut : (2*p : ℝ) ≤ (1-s.right)*N) :
    actualWeightedProgressionCenter s N q (N-2*p) (lowProductLogWeight N p) =
      (∑ n ∈ Finset.Icc 1 N, actualSource s N n*lowProductLogWeight N p n) /
        (q.totient : ℝ) := by
  unfold actualWeightedProgressionCenter
  congr 1
  apply Finset.sum_subset
  · intro n hn
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
      (Finset.mem_Icc.mp hn).2.trans (Nat.sub_le _ _)⟩
  · intro n hn hnnot
    have hzero : actualSource s N n = 0 := by
      by_contra hF
      exact hnnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
        actualSource_nonzero_le_lowProduct_endpoint s N p n hcut hF⟩)
    rw [hzero, zero_mul]

#print axioms sum_lowProductDivisorActualSum_eq_canonical_inner
#print axioms actualLowCompleteQuotientBox_eq_canonical_original
#print axioms actualLowProgressionCenter_full_source
#print axioms lowProduct_hyperbola_row_eq_progression
#print axioms actualWeightedProgression_zero_of_not_unit
#print axioms sum_lowProductDivisorActualSum_eq_progression
#print axioms actualLowCompleteQuotientBox_eq_center_add_defect

end GoldbachChowla.TypeIIDefects

