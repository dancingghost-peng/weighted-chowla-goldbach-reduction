import GoldbachChowla.Analytic.SourceGlobalGridCenter

/-! Finite assembly of unit-sample prefix errors.  A boundary majorant
is summed once as a positive union; its mass is paid with `1 / φ(q)`,
not once per progression or once per box.  No distribution estimate
is a hypothesis of these finite identities and inequalities. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

theorem unitSampleSourcePrefixDiscrepancy_add (F G : Source) (N q y : ℕ) :
    unitSampleSourcePrefixDiscrepancy (fun N n => F N n + G N n) N q y =
      unitSampleSourcePrefixDiscrepancy F N q y +
        unitSampleSourcePrefixDiscrepancy G N q y := by
  unfold unitSampleSourcePrefixDiscrepancy fullSourceProgressionPrefix
  simp only [Finset.sum_add_distrib]
  ring

theorem unitSampleSourcePrefixDiscrepancy_sub (F G : Source) (N q y : ℕ) :
    unitSampleSourcePrefixDiscrepancy (fun N n => F N n - G N n) N q y =
      unitSampleSourcePrefixDiscrepancy F N q y -
        unitSampleSourcePrefixDiscrepancy G N q y := by
  unfold unitSampleSourcePrefixDiscrepancy fullSourceProgressionPrefix
  simp only [Finset.sum_sub_distrib]
  ring

theorem unitSampleSourcePrefixDiscrepancy_smul (c : ℝ) (F : Source) (N q y : ℕ) :
    unitSampleSourcePrefixDiscrepancy (fun N n => c * F N n) N q y =
      c * unitSampleSourcePrefixDiscrepancy F N q y := by
  unfold unitSampleSourcePrefixDiscrepancy fullSourceProgressionPrefix
  simp only [← Finset.mul_sum]
  ring

theorem unitSampleSourcePrefixDiscrepancy_finset_sum {ι : Type*}
    (S : Finset ι) (F : ι → Source) (N q y : ℕ) :
    unitSampleSourcePrefixDiscrepancy (fun N n => ∑ i ∈ S, F i N n) N q y =
      ∑ i ∈ S, unitSampleSourcePrefixDiscrepancy (F i) N q y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [unitSampleSourcePrefixDiscrepancy, fullSourceProgressionPrefix]
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    rw [unitSampleSourcePrefixDiscrepancy_add, ih]

theorem unitSampleSourcePrefixMaxError_add_le (F G : Source) (N q : ℕ) :
    unitSampleSourcePrefixMaxError (fun N n => F N n + G N n) N q ≤
      unitSampleSourcePrefixMaxError F N q + unitSampleSourcePrefixMaxError G N q := by
  apply unitSampleSourcePrefixMaxError_le_of_prefix_bound
  intro y hy
  rw [unitSampleSourcePrefixDiscrepancy_add]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_unitSampleSourcePrefixDiscrepancy_le_max F N q y hy)
    (abs_unitSampleSourcePrefixDiscrepancy_le_max G N q y hy))

theorem unitSampleSourcePrefixMaxError_weighted_sum_le {ι : Type*}
    (S : Finset ι) (c : ι → ℝ) (F : ι → Source) (N q : ℕ) :
    unitSampleSourcePrefixMaxError (fun N n => ∑ i ∈ S, c i * F i N n) N q ≤
      ∑ i ∈ S, |c i| * unitSampleSourcePrefixMaxError (F i) N q := by
  apply unitSampleSourcePrefixMaxError_le_of_prefix_bound
  intro y hy
  rw [unitSampleSourcePrefixDiscrepancy_finset_sum]
  calc
    _ ≤ ∑ i ∈ S, |unitSampleSourcePrefixDiscrepancy (fun N n => c i * F i N n) N q y| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ S, |c i| * |unitSampleSourcePrefixDiscrepancy (F i) N q y| := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [unitSampleSourcePrefixDiscrepancy_smul, abs_mul]
    _ ≤ _ := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
      (abs_unitSampleSourcePrefixDiscrepancy_le_max (F i) N q y hy) (abs_nonneg _))

theorem sourcePrefix_abs_sum_le_majorant (F B : Source) (N y : ℕ)
    (hy : y ≤ N) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 y)
    (hdom : ∀ n ∈ Finset.Icc 1 N, |F N n| ≤ B N n) :
    |∑ n ∈ S, F N n| ≤ ∑ n ∈ S, B N n := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro n hn
  have hn' := Finset.mem_Icc.mp (hS hn)
  exact hdom n (Finset.mem_Icc.mpr ⟨hn'.1, hn'.2.trans hy⟩)

theorem sourcePrefix_majorant_sum_le_mass (B : Source) (N y : ℕ)
    (hy : y ≤ N) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 y)
    (hB : ∀ n ∈ Finset.Icc 1 N, 0 ≤ B N n) :
    (∑ n ∈ S, B N n) ≤ ∑ n ∈ Finset.Icc 1 N, B N n := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    have hn' := Finset.mem_Icc.mp (hS hn)
    exact Finset.mem_Icc.mpr ⟨hn'.1, hn'.2.trans hy⟩
  · intro n hn hnot
    exact hB n hn

theorem unitSampleSourcePrefixDiscrepancy_majorant_le (F B : Source)
    (N q y : ℕ) (hy : y ≤ N)
    (hdom : ∀ n ∈ Finset.Icc 1 N, |F N n| ≤ B N n) :
    |unitSampleSourcePrefixDiscrepancy F N q y| ≤
      unitSampleSourcePrefixMaxError B N q +
        2 * (∑ n ∈ Finset.Icc 1 N, B N n) / (q.totient : ℝ) := by
  have hB : ∀ n ∈ Finset.Icc 1 N, 0 ≤ B N n :=
    fun n hn => (abs_nonneg _).trans (hdom n hn)
  have hphi : (0 : ℝ) ≤ q.totient := Nat.cast_nonneg _
  have hup :
      (∑ n ∈ (Finset.Icc 1 y).filter (fun n => n.Coprime q), B N n) ≤
        ∑ n ∈ Finset.Icc 1 N, B N n :=
    sourcePrefix_majorant_sum_le_mass B N y hy _ (Finset.filter_subset _ _) hB
  have hAP : fullSourceProgressionPrefix B N q y ≤
      unitSampleSourcePrefixMaxError B N q +
        (∑ n ∈ (Finset.Icc 1 y).filter (fun n => n.Coprime q), B N n) /
          (q.totient : ℝ) := by
    have hh := (le_abs_self (unitSampleSourcePrefixDiscrepancy B N q y)).trans
      (abs_unitSampleSourcePrefixDiscrepancy_le_max B N q y hy)
    unfold unitSampleSourcePrefixDiscrepancy at hh
    linarith
  have hAPF : |fullSourceProgressionPrefix F N q y| ≤
      fullSourceProgressionPrefix B N q y :=
    sourcePrefix_abs_sum_le_majorant F B N y hy _ (Finset.filter_subset _ _) hdom
  have hUF := sourcePrefix_abs_sum_le_majorant F B N y hy
    ((Finset.Icc 1 y).filter (fun n => n.Coprime q)) (Finset.filter_subset _ _) hdom
  calc
    _ ≤ |fullSourceProgressionPrefix F N q y| +
        |(∑ n ∈ (Finset.Icc 1 y).filter (fun n => n.Coprime q), F N n) /
          (q.totient : ℝ)| := abs_sub _ _
    _ ≤ fullSourceProgressionPrefix B N q y +
        (∑ n ∈ (Finset.Icc 1 y).filter (fun n => n.Coprime q), B N n) /
          (q.totient : ℝ) := by
      rw [abs_div, abs_of_nonneg hphi]
      exact add_le_add hAPF (div_le_div_of_nonneg_right hUF hphi)
    _ ≤ unitSampleSourcePrefixMaxError B N q +
        2 * (∑ n ∈ (Finset.Icc 1 y).filter (fun n => n.Coprime q), B N n) /
          (q.totient : ℝ) := by
      convert add_le_add_right hAP
        ((∑ n ∈ (Finset.Icc 1 y).filter (fun n => n.Coprime q), B N n) /
          (q.totient : ℝ)) using 1 <;> ring
    _ ≤ _ := add_le_add le_rfl
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hup (by norm_num : (0 : ℝ) ≤ 2)) hphi)

theorem unitSampleSourcePrefixMaxError_majorant_le (F B : Source)
    (N q : ℕ) (hdom : ∀ n ∈ Finset.Icc 1 N, |F N n| ≤ B N n) :
    unitSampleSourcePrefixMaxError F N q ≤ unitSampleSourcePrefixMaxError B N q +
      2 * (∑ n ∈ Finset.Icc 1 N, B N n) / (q.totient : ℝ) := by
  apply unitSampleSourcePrefixMaxError_le_of_prefix_bound
  intro y hy
  exact unitSampleSourcePrefixDiscrepancy_majorant_le F B N q y hy hdom

theorem unitSampleSourcePrefixMaxError_boundary_union_average_le
    (F B : Source) (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hdom : ∀ n ∈ Finset.Icc 1 N, |F N n| ≤ B N n) :
    (∑ q ∈ S, unitSampleSourcePrefixMaxError F N q) ≤
      (∑ q ∈ S, unitSampleSourcePrefixMaxError B N q) +
        2 * (∑ n ∈ Finset.Icc 1 N, B N n) * (1 + Real.log N)^2 := by
  have hmass : 0 ≤ ∑ n ∈ Finset.Icc 1 N, B N n :=
    Finset.sum_nonneg (fun n hn => (abs_nonneg _).trans (hdom n hn))
  calc
    _ ≤ ∑ q ∈ S, (unitSampleSourcePrefixMaxError B N q +
        2 * (∑ n ∈ Finset.Icc 1 N, B N n) / (q.totient : ℝ)) :=
      Finset.sum_le_sum (fun q hq => unitSampleSourcePrefixMaxError_majorant_le F B N q hdom)
    _ = (∑ q ∈ S, unitSampleSourcePrefixMaxError B N q) +
        2 * (∑ n ∈ Finset.Icc 1 N, B N n) * (∑ q ∈ S, 1 / (q.totient : ℝ)) := by
      simp only [Finset.sum_add_distrib, div_eq_mul_inv, one_mul, ← Finset.mul_sum]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sourceGlobalGrid_inv_totient_sum_le N S hS)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hmass))

theorem unitSampleSourcePrefixMaxError_finite_approximation_le {ι : Type*}
    (T : Finset ι) (c : ι → ℝ) (G : ι → Source) (F B : Source) (N q : ℕ)
    (happrox : ∀ n ∈ Finset.Icc 1 N, |F N n - ∑ i ∈ T, c i * G i N n| ≤ B N n) :
    unitSampleSourcePrefixMaxError F N q ≤
      (∑ i ∈ T, |c i| * unitSampleSourcePrefixMaxError (G i) N q) +
        unitSampleSourcePrefixMaxError B N q +
          2 * (∑ n ∈ Finset.Icc 1 N, B N n) / (q.totient : ℝ) := by
  let S : Source := fun N n => ∑ i ∈ T, c i * G i N n
  let R : Source := fun N n => F N n - S N n
  have hR := unitSampleSourcePrefixMaxError_majorant_le R B N q happrox
  have hS := unitSampleSourcePrefixMaxError_weighted_sum_le T c G N q
  apply unitSampleSourcePrefixMaxError_le_of_prefix_bound
  intro y hy
  have hid : unitSampleSourcePrefixDiscrepancy F N q y =
      unitSampleSourcePrefixDiscrepancy S N q y + unitSampleSourcePrefixDiscrepancy R N q y := by
    have hh := unitSampleSourcePrefixDiscrepancy_sub F S N q y
    change unitSampleSourcePrefixDiscrepancy R N q y = _ at hh
    linarith
  rw [hid]
  apply (abs_add_le _ _).trans
  have hs := abs_unitSampleSourcePrefixDiscrepancy_le_max S N q y hy
  have hr := abs_unitSampleSourcePrefixDiscrepancy_le_max R N q y hy
  change unitSampleSourcePrefixMaxError S N q ≤ _ at hS
  linarith

end GoldbachChowla
