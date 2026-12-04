import GoldbachChowla.Basic.Parameters
import Mathlib.Tactic
import Fractional.Marking

/-! Literal arithmetic objects for the new local cost.
No asymptotic upper bound is assumed in this file. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla.PublicSupplement.Fractional

def roughTriple (n : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p<q ∧ q<r ∧ p*q*r=n ∧
    (n : ℝ)^((8 : ℝ)/25)≤p ∧ (n : ℝ)^((8 : ℝ)/25)≤q ∧
    (n : ℝ)^((8 : ℝ)/25)≤r

def badPair (s : Shell) (N n : ℕ) : Prop :=
  shellMem s N n ∧ n.Coprime N ∧ roughTriple n ∧ roughTriple (N-n)

def actualTripleCost (s : Shell) (N : ℕ) : ℝ := by
  classical
  exact 2/Real.log N * ∑ n ∈ Finset.Icc 1 N,
    if badPair s N n then Real.log n * Real.log ((N-n : ℕ) : ℝ) else 0

theorem actualTripleCost_nonneg (s : Shell) (N : ℕ) : 0≤actualTripleCost s N := by
  classical
  unfold actualTripleCost
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro n hn
  split_ifs
  · exact mul_nonneg (Real.log_natCast_nonneg n) (Real.log_natCast_nonneg (N-n))
  · exact le_rfl

theorem badPair_lt_target {s : Shell} {N n : ℕ} (hN : 0<N)
    (h : badPair s N n) : n<N := shellMem_lt_target s hN h.1

theorem badPair_coprime_partner {s : Shell} {N n : ℕ} (h : badPair s N n) :
    (N-n).Coprime N := by
  have hn := h.2.1
  have hlt : n≤N := by
    by_cases hN : 0<N
    · exact (badPair_lt_target hN h).le
    · have hNN : N=0 := by omega
      subst N
      have hright := h.1.2
      simp only [Nat.cast_zero,mul_zero] at hright
      exact_mod_cast hright
  exact (Nat.coprime_self_sub_left hlt).mpr hn

theorem prime_triple_log_sum {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    Real.log (p*q*r : ℕ) = Real.log p+Real.log q+Real.log r := by
  have hp0 : (p : ℝ)≠0 := by exact_mod_cast hp.ne_zero
  have hq0 : (q : ℝ)≠0 := by exact_mod_cast hq.ne_zero
  have hr0 : (r : ℝ)≠0 := by exact_mod_cast hr.ne_zero
  rw [Nat.cast_mul,Nat.cast_mul,Real.log_mul (mul_ne_zero hp0 hq0) hr0,
    Real.log_mul hp0 hq0]

theorem prime_triple_log_coordinates_le_one {N p q r : ℕ} (hN : 1<N)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hprod : p*q*r≤N) :
    Real.log p/Real.log N+Real.log q/Real.log N+Real.log r/Real.log N≤1 := by
  have hNl : 0<Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hprodpos : (0 : ℝ)<(p*q*r : ℕ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  rw [← add_div,← add_div,← prime_triple_log_sum hp hq hr]
  apply (div_le_one hNl).2
  exact Real.log_le_log hprodpos (by exact_mod_cast hprod)

theorem actual_prime_triple_marking_cover {N p q r : ℕ} {lam : ℝ} (hN : 1<N)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hprod : p*q*r≤N)
    (hlam : (1 : ℝ)/3<lam) :
    1≤hingeWeight lam (Real.log p/Real.log N)+
       hingeWeight lam (Real.log q/Real.log N)+hingeWeight lam (Real.log r/Real.log N) := by
  exact hingeWeight_three_cover hlam (prime_triple_log_coordinates_le_one hN hp hq hr hprod)

theorem pair_log_cost_le_two_log {N n : ℕ} (hN : 1<N) (hn : n≤N) :
    2/Real.log N*(Real.log n*Real.log ((N-n : ℕ) : ℝ))≤2*Real.log N := by
  have hNl : 0<Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hnlog : Real.log (n : ℝ)≤Real.log N := by
    by_cases hz : n=0
    · subst n
      simpa using hNl.le
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) (by exact_mod_cast hn)
  have hmlog : Real.log (N-n : ℕ)≤Real.log N := by
    by_cases hz : N-n=0
    · rw [hz]
      simpa using hNl.le
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz)
        (by exact_mod_cast Nat.sub_le N n)
  have hm0 := Real.log_natCast_nonneg (N-n)
  have hmul := mul_le_mul hnlog hmlog hm0 hNl.le
  calc
    _ ≤ 2/Real.log N*(Real.log N*Real.log N) :=
      mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = 2*Real.log N := by field_simp

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.actual_prime_triple_marking_cover
