import GoldbachChowla.Analytic.MoebiusPerron

/-! An elementary unsmoothing bound for the actual Moebius coefficients.
Only the transition interval of the cutoff contributes. -/
set_option autoImplicit false
noncomputable section
open Set Function Filter Complex Real MeasureTheory
open scoped BigOperators

namespace GoldbachChowla

def moebiusSharpSum (X : ℝ) : ℂ :=
  ∑' n : ℕ, if (n : ℝ) ≤ X then (ArithmeticFunction.moebius n : ℂ) else 0

theorem moebiusSmoothedSum_unsmoothing {ν : ℝ → ℝ}
    (hpos : ∀ x > 0, 0 ≤ ν x)
    (hsupp : support ν ⊆ Icc (1/2) 2)
    (hmass : ∫ x in Ioi (0 : ℝ), ν x/x = 1)
    {X ε : ℝ} (hX : 0 < X) (hε : 0 < ε) (hε1 : ε < 1) :
    ‖moebiusSmoothedSum ν ε X - moebiusSharpSum X‖ ≤ 3*ε*X+1 := by
  obtain ⟨c1,hc1,hc1eq,hbelow⟩ := Smooth1Properties_below hsupp hmass
  obtain ⟨c2,hc2,hc2eq,habove⟩ := Smooth1Properties_above hsupp
  have hc1lt : c1 < 1 := by rw [hc1eq]; linarith [Real.log_two_lt_d9]
  have hc2lt : c2 < 2 := by rw [hc2eq]; linarith [Real.log_two_lt_d9]
  let L : ℝ := X*(1-ε)
  let U : ℝ := X*(1+2*ε)
  let n0 : ℕ := ⌊L⌋₊+1
  let n1 : ℕ := ⌈U⌉₊
  let a : ℕ → ℂ := fun n => (ArithmeticFunction.moebius n : ℂ)*Smooth1 ν ε (n/X)
  let b : ℕ → ℂ := fun n => if (n : ℝ) ≤ X then (ArithmeticFunction.moebius n : ℂ) else 0
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hUX : X < U := by dsimp [U]; nlinarith
  have hn1U : U ≤ (n1 : ℝ) := Nat.le_ceil U
  have hn1bound : (n1 : ℝ) < U+1 := Nat.ceil_lt_add_one hU
  have hn0bound : L < (n0 : ℝ) := by simpa [n0] using Nat.lt_floor_add_one L
  have hsmooth0 : ∀ n : ℕ, n1 ≤ n → Smooth1 ν ε (n/X) = 0 := by
    intro n hn
    apply habove ε (n/X) ⟨hε,hε1⟩
    apply (le_div_iff₀ hX).mpr
    have hnn : (n1 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [U] at hn1U
    nlinarith
  have ha0 : ∀ n ∉ Finset.range n1, a n = 0 := by
    intro n hn
    have hn' : n1 ≤ n := Nat.le_of_not_gt (fun hh => hn (Finset.mem_range.mpr hh))
    simp [a,hsmooth0 n hn']
  have hb0 : ∀ n ∉ Finset.range n1, b n = 0 := by
    intro n hn
    have hn' : n1 ≤ n := Nat.le_of_not_gt (fun hh => hn (Finset.mem_range.mpr hh))
    have hnn : (n1 : ℝ) ≤ n := by exact_mod_cast hn'
    have hnX : ¬(n : ℝ) ≤ X := by linarith
    simp [b,hnX]
  have ha : Summable a := summable_of_ne_finset_zero ha0
  have hb : Summable b := summable_of_ne_finset_zero hb0
  have hdiff0 : ∀ n ∉ Finset.Ico n0 n1, a n-b n = 0 := by
    intro n hn
    by_cases hn1 : n1 ≤ n
    · have hnout : n ∉ Finset.range n1 := by simpa using hn1
      rw [ha0 n hnout,hb0 n hnout,sub_self]
    · have hn0 : n < n0 := by
        simp only [Finset.mem_Ico,not_and,not_lt] at hn
        omega
      by_cases hn : n = 0
      · simp [hn,a,b]
      have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hnL : (n : ℝ) ≤ L := by
        have hnfl : n ≤ ⌊L⌋₊ := by dsimp [n0] at hn0; omega
        exact (Nat.cast_le.mpr hnfl).trans (Nat.floor_le hL)
      have hnX : (n : ℝ) ≤ X := by dsimp [L] at hnL; nlinarith
      have hs1 : Smooth1 ν ε (n/X) = 1 := by
        apply hbelow ε (n/X) hε (div_pos hnpos hX)
        apply (div_le_iff₀ hX).mpr
        dsimp [L] at hnL
        nlinarith
      simp [a,b,hnX,hs1]
  have hnorm : ∀ n : ℕ, ‖a n-b n‖ ≤ 1 := by
    intro n
    by_cases hn : n = 0
    · simp [hn,a,b]
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hs0 := Smooth1Nonneg hpos (div_pos hnpos hX) hε
    have hs1 := Smooth1LeOne hpos hmass hε (div_pos hnpos hX)
    have hm : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
      rw [norm_intCast]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
    by_cases hnX : (n : ℝ) ≤ X
    · have heq : a n-b n = (ArithmeticFunction.moebius n : ℂ)*
          ((Smooth1 ν ε (n/X) : ℂ)-1) := by simp [a,b,hnX]; ring
      rw [heq]
      have hs : ‖(Smooth1 ν ε (n/X) : ℂ)-1‖ ≤ (1 : ℝ) := by
        rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      simpa using norm_mul_le_of_le hm hs
    · simp only [b,hnX,↓reduceIte,sub_zero,a]
      have hs : ‖(Smooth1 ν ε (n/X) : ℂ)‖ ≤ (1 : ℝ) := by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs0]
        exact hs1
      simpa using norm_mul_le_of_le hm hs
  have hcard : ((Finset.Ico n0 n1).card : ℝ) ≤ 3*ε*X+1 := by
    rw [Nat.card_Ico]
    by_cases hnn : n0 ≤ n1
    · rw [Nat.cast_sub hnn]
      dsimp [L,U] at hn0bound hn1bound
      nlinarith
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hnn)]
      simp only [Nat.cast_zero]
      positivity
  change ‖(∑' n, a n)-(∑' n,b n)‖ ≤ 3*ε*X+1
  rw [← ha.tsum_sub hb,tsum_eq_sum hdiff0]
  exact ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => hnorm n))).trans
    (by simpa using hcard)

end GoldbachChowla
