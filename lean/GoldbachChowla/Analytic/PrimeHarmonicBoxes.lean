import GoldbachChowla.Analytic.PrimeHarmonicWindow
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact finite prime-harmonic rectangles and finite simple sums.

The grids here are fixed in the variables `log p / log X`.  Their endpoints
are independent of `X`; no shrinking-mesh assertion is used.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Topology

namespace GoldbachChowla.PrimeHarmonic

open Filter

variable {ι κ : Type*} [Fintype ι]

def primeHarmonicBox (X : ℝ) (a b : ι → ℝ) : Finset (ι → ℕ) :=
  Fintype.piFinset (fun i =>
    (Finset.Ioc ⌊X ^ a i⌋₊ ⌊X ^ b i⌋₊).filter Nat.Prime)

def primeHarmonicBoxSum (X : ℝ) (a b : ι → ℝ) : ℝ :=
  ∑ x ∈ primeHarmonicBox X a b, ∏ i, (1 : ℝ) / x i

theorem mem_primeHarmonicBox_iff {X : ℝ} {a b : ι → ℝ} {x : ι → ℕ}
    (hX : 1 < X) :
    x ∈ primeHarmonicBox X a b ↔
      ∀ i, (x i).Prime ∧ a i < Real.log (x i) / Real.log X ∧
        Real.log (x i) / Real.log X ≤ b i := by
  simp only [primeHarmonicBox, Fintype.mem_piFinset,
    mem_primeHarmonicWindow_iff hX]

theorem primeHarmonicBoxSum_eq_prod (X : ℝ) (a b : ι → ℝ) :
    primeHarmonicBoxSum X a b = ∏ i, primeHarmonicWindow X (a i) (b i) := by
  unfold primeHarmonicBoxSum primeHarmonicBox primeHarmonicWindow
  exact (Finset.prod_univ_sum _ (fun (_ : ι) (p : ℕ) => (1 : ℝ) / p)).symm

theorem primeHarmonicBoxSum_eq_reciprocal_product (X : ℝ) (a b : ι → ℝ) :
    primeHarmonicBoxSum X a b =
      ∑ x ∈ primeHarmonicBox X a b, (1 : ℝ) / (∏ i, x i : ℕ) := by
  unfold primeHarmonicBoxSum
  apply Finset.sum_congr rfl
  intro x hx
  simp only [one_div, Nat.cast_prod, Finset.prod_inv_distrib]

theorem primeHarmonicBoxSum_nonneg (X : ℝ) (a b : ι → ℝ) :
    0 ≤ primeHarmonicBoxSum X a b := by
  unfold primeHarmonicBoxSum
  exact Finset.sum_nonneg fun x hx => Finset.prod_nonneg fun i hi => by positivity

theorem primeHarmonicBoxSum_tendsto {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i) :
    Tendsto (fun X : ℝ => primeHarmonicBoxSum X a b) atTop
      (𝓝 (∏ i, Real.log (b i / a i))) := by
  simp_rw [primeHarmonicBoxSum_eq_prod]
  exact tendsto_finsetProd Finset.univ (fun i hi =>
    primeHarmonicWindow_tendsto (ha i) (hab i))

theorem primeHarmonicBoxSum_nat_tendsto {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i) :
    Tendsto (fun N : ℕ => primeHarmonicBoxSum N a b) atTop
      (𝓝 (∏ i, Real.log (b i / a i))) :=
  (primeHarmonicBoxSum_tendsto ha hab).comp tendsto_natCast_atTop_atTop

/-- Any fixed finite simple combination of rectangles has its actual
prime-harmonic limit. Coefficients may have either sign. -/
theorem primeHarmonicBoxes_tendsto (S : Finset κ)
    (a b : κ → ι → ℝ) (c : κ → ℝ)
    (ha : ∀ j ∈ S, ∀ i, 0 < a j i)
    (hab : ∀ j ∈ S, ∀ i, a j i < b j i) :
    Tendsto (fun X : ℝ => ∑ j ∈ S, c j * primeHarmonicBoxSum X (a j) (b j)) atTop
      (𝓝 (∑ j ∈ S, c j * ∏ i, Real.log (b j i / a j i))) := by
  exact tendsto_finsetSum S (fun j hj => tendsto_const_nhds.mul
    (primeHarmonicBoxSum_tendsto (ha j hj) (hab j hj)))

theorem primeHarmonicBoxes_nat_tendsto (S : Finset κ)
    (a b : κ → ι → ℝ) (c : κ → ℝ)
    (ha : ∀ j ∈ S, ∀ i, 0 < a j i)
    (hab : ∀ j ∈ S, ∀ i, a j i < b j i) :
    Tendsto (fun N : ℕ => ∑ j ∈ S, c j * primeHarmonicBoxSum N (a j) (b j)) atTop
      (𝓝 (∑ j ∈ S, c j * ∏ i, Real.log (b j i / a j i))) :=
  (primeHarmonicBoxes_tendsto S a b c ha hab).comp tendsto_natCast_atTop_atTop

theorem primeHarmonicBoxes_eventually_le (S : Finset κ)
    (a b : κ → ι → ℝ) (c : κ → ℝ)
    (ha : ∀ j ∈ S, ∀ i, 0 < a j i)
    (hab : ∀ j ∈ S, ∀ i, a j i < b j i) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (∑ j ∈ S, c j * primeHarmonicBoxSum N (a j) (b j)) ≤
      (∑ j ∈ S, c j * ∏ i, Real.log (b j i / a j i)) + ε := by
  have h := (primeHarmonicBoxes_nat_tendsto S a b c ha hab).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ hε))
  exact h.mono fun N hN => hN.le

/-- A literal finite rectangle majorant bounds any finite tuple sum.
The only comparison hypothesis is the displayed pointwise finite inequality. -/
theorem primeHarmonicBox_majorant (X : ℝ) (T : Finset (ι → ℕ))
    (f : (ι → ℕ) → ℝ) (S : Finset κ) (a b : κ → ι → ℝ) (c : κ → ℝ)
    (hc : ∀ j ∈ S, 0 ≤ c j)
    (hdom : ∀ x ∈ T, f x ≤
      ∑ j ∈ S, if x ∈ primeHarmonicBox X (a j) (b j) then c j else 0) :
    (∑ x ∈ T, f x * ∏ i, (1 : ℝ) / x i) ≤
      ∑ j ∈ S, c j * primeHarmonicBoxSum X (a j) (b j) := by
  have hr : ∀ x : ι → ℕ, 0 ≤ ∏ i, (1 : ℝ) / x i :=
    fun x => Finset.prod_nonneg fun i hi => by positivity
  calc
    _ ≤ ∑ x ∈ T, (∑ j ∈ S,
        if x ∈ primeHarmonicBox X (a j) (b j) then c j else 0) *
          ∏ i, (1 : ℝ) / x i := by
      exact Finset.sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_right (hdom x hx) (hr x)
    _ = ∑ j ∈ S, c j *
        ∑ x ∈ T.filter (fun x => x ∈ primeHarmonicBox X (a j) (b j)),
          ∏ i, (1 : ℝ) / x i := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x hx
      split_ifs <;> ring
    _ ≤ ∑ j ∈ S, c j * primeHarmonicBoxSum X (a j) (b j) := by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (hc j hj)
      unfold primeHarmonicBoxSum
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx => (Finset.mem_filter.mp hx).2) (fun x hx hnot => hr x)

/-- A fixed finite rectangle majorant gives an eventual upper bound with
any prescribed positive error, using the actual prime-harmonic limits. -/
theorem primeHarmonicBox_majorant_eventually_le
    (T : ℕ → Finset (ι → ℕ)) (f : ℕ → (ι → ℕ) → ℝ)
    (S : Finset κ) (a b : κ → ι → ℝ) (c : κ → ℝ)
    (ha : ∀ j ∈ S, ∀ i, 0 < a j i)
    (hab : ∀ j ∈ S, ∀ i, a j i < b j i)
    (hc : ∀ j ∈ S, 0 ≤ c j)
    (hdom : ∀ᶠ N : ℕ in atTop, ∀ x ∈ T N, f N x ≤
      ∑ j ∈ S, if x ∈ primeHarmonicBox N (a j) (b j) then c j else 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (∑ x ∈ T N, f N x * ∏ i, (1 : ℝ) / x i) ≤
      (∑ j ∈ S, c j * ∏ i, Real.log (b j i / a j i)) + ε := by
  filter_upwards [hdom, primeHarmonicBoxes_eventually_le S a b c ha hab hε]
    with N hN hbox
  exact (primeHarmonicBox_majorant N (T N) (f N) S a b c hc hN).trans hbox

theorem log_ratio_le_div_sub {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Real.log (b / a) ≤ (b - a) / a := by
  have hb : 0 < b := ha.trans hab
  calc
    _ ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
    _ = (b - a) / a := by field_simp [ha.ne']

theorem prod_log_ratio_le {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i) :
    (∏ i, Real.log (b i / a i)) ≤ ∏ i, (b i - a i) / a i := by
  apply Finset.prod_le_prod₀
  · intro i hi
    apply Real.log_nonneg
    exact (le_div_iff₀ (ha i)).2 (by simpa using (hab i).le)
  · intro i hi
    exact log_ratio_le_div_sub (ha i) (hab i)

/-- The harmonic rectangle limit is bounded by the ordinary rectangle
volume times the reciprocal lower endpoints. Rational grid endpoints
therefore leave only a finite rational majorant to certify. -/
theorem primeHarmonicBox_majorant_volume_eventually_le
    (T : ℕ → Finset (ι → ℕ)) (f : ℕ → (ι → ℕ) → ℝ)
    (S : Finset κ) (a b : κ → ι → ℝ) (c : κ → ℝ)
    (ha : ∀ j ∈ S, ∀ i, 0 < a j i)
    (hab : ∀ j ∈ S, ∀ i, a j i < b j i)
    (hc : ∀ j ∈ S, 0 ≤ c j)
    (hdom : ∀ᶠ N : ℕ in atTop, ∀ x ∈ T N, f N x ≤
      ∑ j ∈ S, if x ∈ primeHarmonicBox N (a j) (b j) then c j else 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (∑ x ∈ T N, f N x * ∏ i, (1 : ℝ) / x i) ≤
      (∑ j ∈ S, c j * ∏ i, (b j i - a j i) / a j i) + ε := by
  have hlimit : (∑ j ∈ S, c j * ∏ i, Real.log (b j i / a j i)) ≤
      ∑ j ∈ S, c j * ∏ i, (b j i - a j i) / a j i := by
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (prod_log_ratio_le (ha j hj) (hab j hj)) (hc j hj)
  filter_upwards [primeHarmonicBox_majorant_eventually_le T f S a b c ha hab hc hdom hε]
    with N hN
  exact hN.trans (add_le_add hlimit le_rfl)

end GoldbachChowla.PrimeHarmonic
