import GoldbachChowla.Source.SmallFactorCancellation
import GoldbachChowla.Weight.Density
import GoldbachChowla.Analytic.PrefixBridge
import GoldbachChowla.Analytic.WheelBudgetError
import GoldbachChowla.Analytic.DivisorCubeHarmonic

/-! Elementary row envelopes for the actual arithmetic source. These bounds
pay a divisor-weighted Cauchy cost; no distribution estimate is asserted. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

theorem totient_ratio_le_divisorCount (q : ℕ) :
    (q : ℝ)/(q.totient : ℝ) ≤ (q.divisors.card : ℝ) := by
  rw [paper_totient_divisor_identity]
  calc
    _ ≤ ∑ _d ∈ q.divisors, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      have hdpos := Nat.pos_of_mem_divisors hd
      have hphi : (1 : ℝ) ≤ d.totient := by
        exact_mod_cast Nat.totient_pos.mpr hdpos
      have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      have hsq : (ArithmeticFunction.moebius d : ℝ)^2 ≤ 1 := by
        have hh := (abs_le.mp hmu)
        nlinarith [sq_nonneg ((ArithmeticFunction.moebius d : ℝ)+1),
          sq_nonneg ((ArithmeticFunction.moebius d : ℝ)-1)]
      apply (div_le_one (by linarith : (0 : ℝ) < d.totient)).mpr
      exact hsq.trans hphi
    _ = _ := by simp

theorem progression_subset_card_le {S : Finset ℕ} (N q a : ℕ)
    (hS : ∀ n ∈ S, n ≤ N ∧ Nat.ModEq q n a) :
    S.card ≤ N/q+1 := by
  by_cases hq : q = 0
  · subst q
    have hsub : S ⊆ {a} := by
      intro n hn
      have hm := (hS n hn).2
      simpa only [Nat.modEq_zero_iff, Finset.mem_singleton] using hm
    exact (Finset.card_le_card hsub).trans (by simp)
  have hmap : Set.MapsTo (fun n : ℕ => n/q) (↑S : Set ℕ)
      (↑(Finset.range (N/q+1)) : Set ℕ) := by
    intro n hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hS n hn).1))
  have hinj : Set.InjOn (fun n : ℕ => n/q) (↑S : Set ℕ) := by
    intro n hn m hm heq
    change n/q = m/q at heq
    have hrem : n%q = m%q := ((hS n hn).2).trans ((hS m hm).2).symm
    calc
      n = n%q+q*(n/q) := (Nat.mod_add_div n q).symm
      _ = m%q+q*(m/q) := by rw [hrem,heq]
      _ = m := Nat.mod_add_div m q
  simpa using Finset.card_le_card_of_injOn (fun n : ℕ => n/q) hmap hinj

def actualSourceProgressionPrefix (s : Shell) (N q y : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ico 1 N).filter (fun n => n ≤ y ∧ Nat.ModEq q n N), actualSource s N n

def actualSourcePrefixError (s : Shell) (N q y : ℕ) : ℝ :=
  |actualSourceProgressionPrefix s N q y -
    actualDensity*shellPrefixLength s N y/(q.totient : ℝ)|

theorem shellPrefixLength_le_target (s : Shell) (N y : ℕ) (hy : y ≤ N) :
    shellPrefixLength s N y ≤ N := by
  unfold shellPrefixLength intervalPrefixLength
  apply max_le (Nat.cast_nonneg N)
  have hmin : min (y : ℝ) (s.right*N) ≤ y := min_le_left _ _
  have hyR : (y : ℝ) ≤ N := by exact_mod_cast hy
  nlinarith [mul_nonneg s.left_pos.le (Nat.cast_nonneg N)]

theorem actualSourceProgressionPrefix_abs_le (s : Shell) (N q y : ℕ) :
    |actualSourceProgressionPrefix s N q y| ≤
      ((N : ℝ)/(q : ℝ)+1)*Real.log N*((16/5 : ℝ)*2^16) := by
  let S := (Finset.Ico 1 N).filter (fun n => n ≤ y ∧ Nat.ModEq q n N)
  have hcard : S.card ≤ N/q+1 := progression_subset_card_le N q N (by
    intro n hn
    obtain ⟨hr,_,hmod⟩ := Finset.mem_filter.mp hn
    exact ⟨(Finset.mem_Ico.mp hr).2.le,hmod⟩)
  have hcardR : (S.card : ℝ) ≤ (N : ℝ)/(q : ℝ)+1 := by
    have hcast : (S.card : ℝ) ≤ (N/q : ℕ)+1 := by exact_mod_cast hcard
    have hquot : ((N/q : ℕ) : ℝ) ≤ (N : ℝ)/(q : ℝ) := Nat.cast_div_le
    exact hcast.trans (add_le_add hquot le_rfl)
  calc
    _ ≤ ∑ n ∈ S, |actualSource s N n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ S, Real.log N*((16/5 : ℝ)*2^16) := by
      apply Finset.sum_le_sum
      intro n hn
      exact actualSource_abs_le_uniform_log_target s N n (Finset.mem_filter.mp hn).1
    _ = (S.card : ℝ)*(Real.log N*((16/5 : ℝ)*2^16)) := by simp
    _ ≤ ((N : ℝ)/(q : ℝ)+1)*(Real.log N*((16/5 : ℝ)*2^16)) :=
      mul_le_mul_of_nonneg_right hcardR (by positivity)
    _ = _ := by ring

theorem actualSourcePrefixError_le_envelope (s : Shell) (N q y : ℕ)
    (hq : 0 < q) (hy : y ≤ N) :
    actualSourcePrefixError s N q y ≤
      ((N : ℝ)/(q : ℝ)+1)*Real.log N*((16/5 : ℝ)*2^16) +
        |actualDensity| * ((N : ℝ)/(q : ℝ))*(q.divisors.card : ℝ) := by
  have hphi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hs0 : 0 ≤ shellPrefixLength s N y := intervalPrefixLength_nonneg _ _ _
  have hcenter : |actualDensity*shellPrefixLength s N y/(q.totient : ℝ)| ≤
      |actualDensity| * ((N : ℝ)/(q : ℝ))*(q.divisors.card : ℝ) := by
    rw [abs_div,abs_mul,abs_of_pos hphi,
      abs_of_nonneg hs0]
    calc
      _ ≤ |actualDensity| * (N : ℝ)/(q.totient : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (shellPrefixLength_le_target s N y hy) (abs_nonneg _)) hphi.le
      _ = (|actualDensity| * ((N : ℝ)/(q : ℝ)))*((q : ℝ)/(q.totient : ℝ)) := by
        field_simp [hqr.ne', hphi.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (totient_ratio_le_divisorCount q) (by positivity)
  exact (abs_sub _ _).trans (add_le_add (actualSourceProgressionPrefix_abs_le s N q y) hcenter)

def actualSourceEnvelopeConstant : ℝ := 2*((16/5 : ℝ)*2^16) + |actualDensity|

theorem actualSourceEnvelopeConstant_pos : 0 < actualSourceEnvelopeConstant := by
  dsimp [actualSourceEnvelopeConstant]
  nlinarith [abs_nonneg actualDensity]

theorem actualSourcePrefixError_le_divisor_envelope (s : Shell) (N q y : ℕ)
    (hq : 0 < q) (hqN : q ≤ N) (hy : y ≤ N) (hL : 1 ≤ Real.log N) :
    actualSourcePrefixError s N q y ≤
      actualSourceEnvelopeConstant*(N : ℝ)*Real.log N*(q.divisors.card : ℝ)/(q : ℝ) := by
  let X : ℝ := (N : ℝ)/(q : ℝ)
  let C : ℝ := (16/5 : ℝ)*2^16
  let T : ℝ := q.divisors.card
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hX : 1 ≤ X := (one_le_div hqr).mpr (by exact_mod_cast hqN)
  have hT : 1 ≤ T := by
    have hmem : 1 ∈ q.divisors := Nat.mem_divisors.mpr ⟨one_dvd q,hq.ne'⟩
    have hnat : 1 ≤ q.divisors.card := Finset.card_pos.mpr ⟨1,hmem⟩
    dsimp [T]
    exact_mod_cast hnat
  have hA : 0 ≤ 2*X*Real.log N*C := by dsimp [C]; positivity
  have hB : 0 ≤ |actualDensity| * X*T := by positivity
  calc
    _ ≤ (X+1)*Real.log N*C + |actualDensity| * X*T :=
      actualSourcePrefixError_le_envelope s N q y hq hy
    _ ≤ 2*X*Real.log N*C + |actualDensity| * X*T := by
      apply add_le_add _ le_rfl
      have hh : X+1 ≤ 2*X := by linarith
      have ht := mul_le_mul_of_nonneg_right hh
        (show 0 ≤ Real.log N*C by dsimp [C]; positivity)
      nlinarith only [ht]
    _ ≤ (2*X*Real.log N*C)*T + (|actualDensity| * X*T)*Real.log N :=
      add_le_add (le_mul_of_one_le_right hA hT) (le_mul_of_one_le_right hB hL)
    _ = _ := by dsimp [actualSourceEnvelopeConstant,X,C,T]; ring

end GoldbachChowla
