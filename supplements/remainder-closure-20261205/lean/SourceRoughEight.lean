import SourceRankCaps
import TypeIIDefects.OneRootSieve
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.CoefficientAudit

theorem actualSource_nonzero_log_coordinate_gt_eighth
    (s : Shell) (N n : ℕ) (hF : actualSource s N n ≠ 0)
    (z : ℝ) (hz : z ∈ logVector n n) : (1/8 : ℝ) < z := by
  have hn := actualSource_nonzero_gt_one s N n hF
  by_cases hp : n.Prime
  · obtain ⟨p, hpm, rfl⟩ := List.mem_map.mp hz
    have hpd := Nat.dvd_of_mem_primeFactorsList hpm
    have hpp := Nat.prime_of_mem_primeFactorsList hpm
    have hpn : p = n := (Nat.dvd_prime hp).mp hpd |>.resolve_left hpp.ne_one
    subst p
    have hlog : Real.log (n : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast hn))
    simp only [div_self hlog]
    norm_num
  · have hrough := actualSource_nonzero_rough s N n hF
    have hsq := actualSource_nonzero_squarefree s N n hF
    have hcoag := (actualSource_composite_support s N n hF hp).1
    have hH := logVector_weightH_of_rough_composite n hn hrough hcoag hp
    by_contra hnot
    have hsmall : ∃ z ∈ logVector n n, z ≤ (1/8 : ℝ) :=
      ⟨z, hz, le_of_not_gt hnot⟩
    have hzero := indexSubsetSum_eq_zero_of_small_coordinate hH hsmall
    have hw := actualSource_integerWeight_ne_zero s N n hF
    rw [integerWeight_eq_indexSubsetSum_of_rough_squarefree n hn hrough hsq, hzero] at hw
    exact hw rfl

theorem actualSource_nonzero_prime_power_eight
    (s : Shell) (N n p : ℕ) (hF : actualSource s N n ≠ 0)
    (hp : p.Prime) (hpd : p ∣ n) : n < p^8 := by
  have hn := actualSource_nonzero_gt_one s N n hF
  have hn0 : n ≠ 0 := by omega
  have hpm : p ∈ n.primeFactorsList := (Nat.mem_primeFactorsList hn0).mpr ⟨hp,hpd⟩
  have hz : Real.log (p : ℝ) / Real.log (n : ℝ) ∈ logVector n n :=
    List.mem_map.mpr ⟨p,hpm,rfl⟩
  have hc := actualSource_nonzero_log_coordinate_gt_eighth s N n hF _ hz
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hl : Real.log (n : ℝ) < Real.log ((p : ℝ)^8) := by
    rw [Real.log_pow]
    have hmul := (lt_div_iff₀ hln).mp hc
    norm_num at hmul ⊢
    nlinarith
  have hR := (Real.log_lt_log_iff hnR (pow_pos hpR 8)).mp hl
  exact_mod_cast hR

namespace TypeIIDefects
open GoldbachChowla.TypeIIDefects

theorem actualSource_nonzero_oneRoot_sifted_eighth (s : Shell) (N A R v : ℕ)
    (hcut : (R : ℝ)^8 ≤ s.left*N)
    (hF : actualSource s N (N-A*v) ≠ 0) :
    (oneRootProduct A R).Coprime (oneRootAffineValue N A v) := by
  have hn := actualSource_nonzero_gt_one s N (N-A*v) hF
  have hle : A*v ≤ N := by omega
  rw [oneRootAffineValue_eq_sub N A v hle]
  apply Nat.coprime_prod_left_iff.mpr
  intro ell hell
  have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hell).1
  apply hprime.coprime_iff_not_dvd.mpr
  intro hd
  have hrough := actualSource_nonzero_prime_power_eight s N (N-A*v) ell hF hprime hd
  have hellR : ell ≤ R := hprime.dvd_primorial_iff.mp
    (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hell).1)
  have hpow : ell^8 ≤ R^8 := Nat.pow_le_pow_left hellR 8
  have hshell := (actualSource_support s N (N-A*v) hF).1.1
  have hnR : (R : ℝ)^8 < (N-A*v : ℕ) := hcut.trans_lt hshell
  have hnR' : R^8 < N-A*v := by exact_mod_cast hnR
  omega

theorem actualSourceRow_card_le_eighth (s : Shell) (N A R a b : ℕ)
    (hab : a ≤ b) (hR : 1 ≤ R) (hcut : (R : ℝ)^8 ≤ s.left*N) :
    ((actualSourceRow s N A a b).card : ℝ) ≤
      ((b : ℝ)-a)/oneRootFiniteDenominator A R +
        (R : ℝ)^2*(1+Real.log R)^10 := by
  have hsub : actualSourceRow s N A a b ⊆ (Finset.Ico a b).filter (fun v =>
      (oneRootProduct A R).Coprime (oneRootAffineValue N A v)) := by
    intro v hv
    obtain ⟨hv, hF⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr
      ⟨hv, actualSource_nonzero_oneRoot_sifted_eighth s N A R v hcut hF⟩
  have hc : ((actualSourceRow s N A a b).card : ℝ) ≤
      ((Finset.Ico a b).filter (fun v =>
      (oneRootProduct A R).Coprime (oneRootAffineValue N A v))).card := by
    exact_mod_cast Finset.card_le_card hsub
  exact hc.trans (oneRoot_interval_sieve_upper N A R a b hab hR)

end TypeIIDefects

#print axioms actualSource_nonzero_log_coordinate_gt_eighth
#print axioms actualSource_nonzero_prime_power_eight
#print axioms TypeIIDefects.actualSource_nonzero_oneRoot_sifted_eighth
#print axioms TypeIIDefects.actualSourceRow_card_le_eighth
end GoldbachChowla.CoefficientAudit
