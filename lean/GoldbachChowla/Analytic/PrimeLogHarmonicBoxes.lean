import GoldbachChowla.Analytic.PrimeHarmonicBoxes

/-! Logarithmically weighted prime rectangles on a fixed logarithmic grid.

The first elementary Mertens theorem gives ordinary box volume after each
prime axis is weighted by `log p / (p log X)`.  No prime number theorem,
Jacobian, or weak convergence theorem is used by these declarations.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Topology

namespace GoldbachChowla.PrimeHarmonic

open Filter Finset Real

variable {ι κ : Type*} [Fintype ι]

def primeLogHarmonicWindow (X a b : ℝ) : ℝ :=
  (∑ p ∈ (Finset.Ioc ⌊X ^ a⌋₊ ⌊X ^ b⌋₊).filter Nat.Prime,
    Real.log p / (p : ℝ)) / Real.log X

theorem primeLogReciprocal_window_eq_sub {x y : ℝ} (hxy : x ≤ y) :
    (∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p / (p : ℝ)) =
      primeLogReciprocal y - primeLogReciprocal x := by
  unfold primeLogReciprocal
  rw [primesUpTo_eq_filter_Icc, primesUpTo_eq_filter_Icc]
  simp only [Finset.sum_filter]
  exact sum_Ioc_eq_prefix_sub
    (fun p : ℕ => if p.Prime then Real.log p / (p : ℝ) else 0) (Nat.floor_mono hxy)

theorem primeLogHarmonicWindow_rate {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C X₀ : ℝ, 0 < C ∧ ∀ X : ℝ, X₀ ≤ X →
      |primeLogHarmonicWindow X a b - (b - a)| ≤ C / Real.log X := by
  obtain ⟨C, hC, hfirst⟩ := mertensFirst
  refine ⟨2*C, exp (max 1 (log 2/a)), by positivity, ?_⟩
  intro X hX
  have hXp : 0 < X := (exp_pos _).trans_le hX
  have hlog : max 1 (log 2/a) ≤ log X := (Real.le_log_iff_exp_le hXp).mpr hX
  have hlog1 : 1 ≤ log X := (le_max_left _ _).trans hlog
  have hlogp : 0 < log X := zero_lt_one.trans_le hlog1
  have hX1 : 1 ≤ X := (Real.log_nonneg_iff hXp).mp hlogp.le
  have hpowap : 0 < X^a := rpow_pos_of_pos hXp _
  have hpow2 : (2 : ℝ) ≤ X^a := by
    apply (log_le_log_iff (by norm_num) hpowap).mp
    rw [log_rpow hXp]
    have hh := (le_max_right 1 (log 2/a)).trans hlog
    simpa only [mul_comm] using (div_le_iff₀ ha).mp hh
  have hpowers : X^a ≤ X^b := rpow_le_rpow_of_exponent_le hX1 hab.le
  have heq : primeLogHarmonicWindow X a b - (b-a) =
      ((primeLogReciprocal (X^b) - log (X^b)) -
        (primeLogReciprocal (X^a) - log (X^a))) / log X := by
    unfold primeLogHarmonicWindow
    rw [primeLogReciprocal_window_eq_sub hpowers, log_rpow hXp, log_rpow hXp]
    field_simp [hlogp.ne'] <;> ring
  rw [heq, abs_div, abs_of_pos hlogp]
  apply div_le_div_of_nonneg_right _ hlogp.le
  calc
    _ ≤ |primeLogReciprocal (X^b) - log (X^b)| +
        |primeLogReciprocal (X^a) - log (X^a)| := abs_sub _ _
    _ ≤ C+C := add_le_add (hfirst _ (hpow2.trans hpowers)) (hfirst _ hpow2)
    _ = 2*C := by ring

theorem primeLogHarmonicWindow_tendsto {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun X : ℝ => primeLogHarmonicWindow X a b) atTop (𝓝 (b-a)) := by
  obtain ⟨C, X₀, hC, hbound⟩ := primeLogHarmonicWindow_rate ha hab
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  have hzero : Tendsto (fun X : ℝ => C/Real.log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  refine squeeze_zero' (Eventually.of_forall fun X => abs_nonneg _) ?_ hzero
  filter_upwards [eventually_ge_atTop X₀] with X hX
  exact hbound X hX

theorem primeLogHarmonicWindow_nat_tendsto {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun N : ℕ => primeLogHarmonicWindow N a b) atTop (𝓝 (b-a)) :=
  (primeLogHarmonicWindow_tendsto ha hab).comp tendsto_natCast_atTop_atTop

def primeLogHarmonicBoxSum (X : ℝ) (a b : ι → ℝ) : ℝ :=
  ∑ x ∈ primeHarmonicBox X a b, ∏ i, (Real.log (x i)/(x i : ℝ))/Real.log X

theorem primeLogHarmonicBoxSum_eq_prod (X : ℝ) (a b : ι → ℝ) :
    primeLogHarmonicBoxSum X a b = ∏ i, primeLogHarmonicWindow X (a i) (b i) := by
  unfold primeLogHarmonicBoxSum primeHarmonicBox primeLogHarmonicWindow
  simp_rw [Finset.sum_div]
  exact (Finset.prod_univ_sum _
    (fun (_ : ι) (p : ℕ) => (Real.log p/(p : ℝ))/Real.log X)).symm

theorem primeLogHarmonicBoxSum_eq_weighted_product (X : ℝ) (a b : ι → ℝ) :
    primeLogHarmonicBoxSum X a b =
      (∑ x ∈ primeHarmonicBox X a b,
        (∏ i, Real.log (x i))/((∏ i, x i : ℕ) : ℝ)) / (Real.log X)^Fintype.card ι := by
  unfold primeLogHarmonicBoxSum
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Nat.cast_prod]

theorem primeLogHarmonicBoxSum_nonneg {X : ℝ} (hX : 1 < X) (a b : ι → ℝ) :
    0 ≤ primeLogHarmonicBoxSum X a b := by
  unfold primeLogHarmonicBoxSum
  apply Finset.sum_nonneg
  intro x hx
  apply Finset.prod_nonneg
  intro i hi
  exact div_nonneg (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    (Real.log_pos hX).le

theorem primeLogHarmonicBoxSum_tendsto {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i) :
    Tendsto (fun X : ℝ => primeLogHarmonicBoxSum X a b) atTop
      (𝓝 (∏ i, (b i-a i))) := by
  simp_rw [primeLogHarmonicBoxSum_eq_prod]
  exact tendsto_finsetProd Finset.univ (fun i hi =>
    primeLogHarmonicWindow_tendsto (ha i) (hab i))

theorem primeLogHarmonicBoxSum_nat_tendsto {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i) :
    Tendsto (fun N : ℕ => primeLogHarmonicBoxSum N a b) atTop
      (𝓝 (∏ i, (b i-a i))) :=
  (primeLogHarmonicBoxSum_tendsto ha hab).comp tendsto_natCast_atTop_atTop

theorem primeLogHarmonicBoxes_tendsto (S : Finset κ)
    (a b : κ → ι → ℝ) (c : κ → ℝ)
    (ha : ∀ j ∈ S, ∀ i, 0 < a j i) (hab : ∀ j ∈ S, ∀ i, a j i < b j i) :
    Tendsto (fun X : ℝ => ∑ j ∈ S, c j*primeLogHarmonicBoxSum X (a j) (b j)) atTop
      (𝓝 (∑ j ∈ S, c j*∏ i, (b j i-a j i))) := by
  exact tendsto_finsetSum S (fun j hj => tendsto_const_nhds.mul
    (primeLogHarmonicBoxSum_tendsto (ha j hj) (hab j hj)))

theorem primeLogHarmonicBoxes_nat_tendsto (S : Finset κ)
    (a b : κ → ι → ℝ) (c : κ → ℝ)
    (ha : ∀ j ∈ S, ∀ i, 0 < a j i) (hab : ∀ j ∈ S, ∀ i, a j i < b j i) :
    Tendsto (fun N : ℕ => ∑ j ∈ S, c j*primeLogHarmonicBoxSum N (a j) (b j)) atTop
      (𝓝 (∑ j ∈ S, c j*∏ i, (b j i-a j i))) :=
  (primeLogHarmonicBoxes_tendsto S a b c ha hab).comp tendsto_natCast_atTop_atTop

theorem primeLogHarmonicBox_majorant {X : ℝ} (hX : 1 < X) (T : Finset (ι → ℕ))
    (f : (ι → ℕ) → ℝ) (S : Finset κ) (a b : κ → ι → ℝ) (c : κ → ℝ)
    (hc : ∀ j ∈ S, 0 ≤ c j)
    (hdom : ∀ x ∈ T, f x ≤
      ∑ j ∈ S, if x ∈ primeHarmonicBox X (a j) (b j) then c j else 0) :
    (∑ x ∈ T, f x*∏ i, (Real.log (x i)/(x i : ℝ))/Real.log X) ≤
      ∑ j ∈ S, c j*primeLogHarmonicBoxSum X (a j) (b j) := by
  have hr : ∀ x : ι → ℕ, 0 ≤ ∏ i, (Real.log (x i)/(x i : ℝ))/Real.log X := by
    intro x
    exact Finset.prod_nonneg fun i hi =>
      div_nonneg (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
        (Real.log_pos hX).le
  calc
    _ ≤ ∑ x ∈ T, (∑ j ∈ S,
        if x ∈ primeHarmonicBox X (a j) (b j) then c j else 0)*
          ∏ i, (Real.log (x i)/(x i : ℝ))/Real.log X := by
      exact Finset.sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_right (hdom x hx) (hr x)
    _ = ∑ j ∈ S, c j*
        ∑ x ∈ T.filter (fun x => x ∈ primeHarmonicBox X (a j) (b j)),
          ∏ i, (Real.log (x i)/(x i : ℝ))/Real.log X := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x hx
      split_ifs <;> ring
    _ ≤ ∑ j ∈ S, c j*primeLogHarmonicBoxSum X (a j) (b j) := by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (hc j hj)
      unfold primeLogHarmonicBoxSum
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx => (Finset.mem_filter.mp hx).2) (fun x hx hnot => hr x)

/-- Fixed positive rectangle majorants pay exactly their ordinary volumes
in the prime logarithmic harmonic limit. -/
theorem primeLogHarmonicBox_majorant_volume_eventually_le
    (T : ℕ → Finset (ι → ℕ)) (f : ℕ → (ι → ℕ) → ℝ)
    (S : Finset κ) (a b : κ → ι → ℝ) (c : κ → ℝ)
    (ha : ∀ j ∈ S, ∀ i, 0 < a j i) (hab : ∀ j ∈ S, ∀ i, a j i < b j i)
    (hc : ∀ j ∈ S, 0 ≤ c j)
    (hdom : ∀ᶠ N : ℕ in atTop, ∀ x ∈ T N, f N x ≤
      ∑ j ∈ S, if x ∈ primeHarmonicBox N (a j) (b j) then c j else 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (∑ x ∈ T N, f N x*∏ i, (Real.log (x i)/(x i : ℝ))/Real.log N) ≤
        (∑ j ∈ S, c j*∏ i, (b j i-a j i)) + ε := by
  have hbox := (primeLogHarmonicBoxes_nat_tendsto S a b c ha hab).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ hε))
  filter_upwards [hdom, hbox, eventually_ge_atTop (2 : ℕ)] with N hN hbN hN2
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN2
  exact (primeLogHarmonicBox_majorant hN1 (T N) (f N) S a b c hc hN).trans hbN.le

end GoldbachChowla.PrimeHarmonic
