import GoldbachChowla.Analytic.SourcePrimeProducts
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Elementary prime-product band counts and located-axis envelopes.

Every product fiber has at most `k!` prime tuples.  This pays integer and
real product bands, reciprocal sums, and a face envelope after one axis has
actually been located in a short interval.  Locating arithmetic points near
a normalized proper affine face is a separate geometric obligation.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

theorem sourcePrimeTuple_product_pos {k : ℕ} (x : Fin k → ℕ)
    (hprime : ∀ i, (x i).Prime) : 0 < ∏ i, x i := by
  exact Finset.prod_pos (fun i _ => (hprime i).pos)

theorem sourcePrimeTuples_weighted_sum_le_factorial {k : ℕ}
    (S : Finset (Fin k → ℕ)) (T : Finset ℕ) (w : ℕ → ℝ)
    (hprime : ∀ x ∈ S, ∀ i, (x i).Prime)
    (hmap : ∀ x ∈ S, (∏ i, x i) ∈ T) (hw : ∀ n ∈ T, 0 ≤ w n) :
    (∑ x ∈ S, w (∏ i, x i)) ≤ (k.factorial : ℝ) * ∑ n ∈ T, w n := by
  rw [← Finset.sum_fiberwise_of_maps_to' hmap w]
  simp_rw [Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ ∑ n ∈ T, (k.factorial : ℝ) * w n := by
      apply Finset.sum_le_sum
      intro n hn
      have hcard := sourcePrimeTuples_card_le_factorial k n
        (S.filter (fun x => (∏ i, x i) = n))
        (fun x hx i => hprime x (Finset.mem_filter.mp hx).1 i)
        (fun x hx => (Finset.mem_filter.mp hx).2)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hw n hn)
    _ = _ := by rw [Finset.mul_sum]

theorem sourcePrimeTuples_card_le_product_set {k : ℕ}
    (S : Finset (Fin k → ℕ)) (T : Finset ℕ)
    (hprime : ∀ x ∈ S, ∀ i, (x i).Prime)
    (hmap : ∀ x ∈ S, (∏ i, x i) ∈ T) :
    S.card ≤ k.factorial * T.card := by
  have h := sourcePrimeTuples_weighted_sum_le_factorial S T (fun _ => 1)
    hprime hmap (fun _ _ => zero_le_one)
  have hcast : (S.card : ℝ) ≤ (k.factorial : ℝ) * (T.card : ℝ) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using h
  exact_mod_cast hcast

theorem sourcePrimeTuples_card_le_natInterval {k : ℕ}
    (S : Finset (Fin k → ℕ)) (A B : ℕ)
    (hprime : ∀ x ∈ S, ∀ i, (x i).Prime)
    (hband : ∀ x ∈ S, (∏ i, x i) ∈ Finset.Icc A B) :
    S.card ≤ k.factorial * (B + 1 - A) := by
  simpa only [Nat.card_Icc] using
    sourcePrimeTuples_card_le_product_set S (Finset.Icc A B) hprime hband

private theorem sourceNatFinset_card_le_realInterval_nonneg
    (T : Finset ℕ) (A B : ℝ) (hA : 0 ≤ A) (hAB : A ≤ B)
    (hband : ∀ n ∈ T, A ≤ (n : ℝ) ∧ (n : ℝ) ≤ B) :
    (T.card : ℝ) ≤ B - A + 1 := by
  have hB : 0 ≤ B := hA.trans hAB
  have hsub : T ⊆ Finset.Icc ⌈A⌉₊ ⌊B⌋₊ := by
    intro n hn
    exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (hband n hn).1, Nat.le_floor (hband n hn).2⟩
  have hceil : ⌈A⌉₊ ≤ ⌊B⌋₊ + 1 :=
    (Nat.ceil_mono hAB).trans (Nat.ceil_le_floor_add_one B)
  have hcard : ((Finset.Icc ⌈A⌉₊ ⌊B⌋₊).card : ℝ) =
      (⌊B⌋₊ : ℝ) + 1 - (⌈A⌉₊ : ℝ) := by
    rw [Nat.card_Icc, Nat.cast_sub hceil, Nat.cast_add, Nat.cast_one]
  calc
    (T.card : ℝ) ≤ ((Finset.Icc ⌈A⌉₊ ⌊B⌋₊).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    _ = _ := hcard
    _ ≤ B - A + 1 := by linarith [Nat.floor_le hB, Nat.le_ceil A]

/-- Integer counting inside an arbitrary closed real interval.  The `+1`
retains exact endpoint values, including a singleton interval. -/
theorem sourceNatFinset_card_le_realInterval
    (T : Finset ℕ) (A B : ℝ) (hAB : A ≤ B)
    (hband : ∀ n ∈ T, A ≤ (n : ℝ) ∧ (n : ℝ) ≤ B) :
    (T.card : ℝ) ≤ B - A + 1 := by
  by_cases hT : T.Nonempty
  · obtain ⟨n, hn⟩ := hT
    have hB : 0 ≤ B := (Nat.cast_nonneg n).trans (hband n hn).2
    have hclip := sourceNatFinset_card_le_realInterval_nonneg T (max 0 A) B
      (le_max_left _ _) (max_le hB hAB)
      (fun m hm => ⟨max_le (Nat.cast_nonneg _) (hband m hm).1, (hband m hm).2⟩)
    exact hclip.trans (by linarith [le_max_right (0 : ℝ) A])
  · have hempty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    rw [hempty]
    norm_num only [Finset.card_empty, Nat.cast_zero]
    linarith

theorem sourcePrimeTuples_card_le_realInterval {k : ℕ}
    (S : Finset (Fin k → ℕ)) (A B : ℝ) (hAB : A ≤ B)
    (hprime : ∀ x ∈ S, ∀ i, (x i).Prime)
    (hband : ∀ x ∈ S, A ≤ ((∏ i, x i : ℕ) : ℝ) ∧ ((∏ i, x i : ℕ) : ℝ) ≤ B) :
    (S.card : ℝ) ≤ (k.factorial : ℝ) * (B - A + 1) := by
  let T : Finset ℕ := S.image (fun x => ∏ i, x i)
  have hcard := sourcePrimeTuples_card_le_product_set S T hprime
    (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  have hT := sourceNatFinset_card_le_realInterval T A B hAB (by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    exact hband x hx)
  have hcast : (S.card : ℝ) ≤ (k.factorial : ℝ) * (T.card : ℝ) := by exact_mod_cast hcard
  exact hcast.trans (mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _))

theorem sourcePrimeTuples_card_le_product_upper {k : ℕ}
    (S : Finset (Fin k → ℕ)) (M : ℕ)
    (hprime : ∀ x ∈ S, ∀ i, (x i).Prime)
    (hprod : ∀ x ∈ S, (∏ i, x i) ≤ M) : S.card ≤ k.factorial * M := by
  have hmap : ∀ x ∈ S, (∏ i, x i) ∈ Finset.Icc 1 M := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨sourcePrimeTuple_product_pos x (hprime x hx), hprod x hx⟩
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using
    sourcePrimeTuples_card_le_product_set S (Finset.Icc 1 M) hprime hmap

theorem sourcePrimeTuples_reciprocal_sum_le {k : ℕ}
    (S : Finset (Fin k → ℕ)) (M : ℕ)
    (hprime : ∀ x ∈ S, ∀ i, (x i).Prime)
    (hprod : ∀ x ∈ S, (∏ i, x i) ≤ M) :
    (∑ x ∈ S, ((∏ i, x i : ℕ) : ℝ)⁻¹) ≤
      (k.factorial : ℝ) * (1 + Real.log (M : ℝ)) := by
  have hmap : ∀ x ∈ S, (∏ i, x i) ∈ Finset.Icc 1 M := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨sourcePrimeTuple_product_pos x (hprime x hx), hprod x hx⟩
  have hsum := sourcePrimeTuples_weighted_sum_le_factorial S (Finset.Icc 1 M)
    (fun n => (n : ℝ)⁻¹) hprime hmap (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  have hH : (∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹) ≤ 1 + Real.log (M : ℝ) := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log M
  exact hsum.trans (mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _))

/-- Once one coordinate is genuinely confined to an interval of width at
most `a*N/product(other coordinates)`, integer counting suffices for the
whole envelope.  The confined coordinate itself need not be prime. -/
theorem sourcePrimeTuples_located_axis_mass_le {k : ℕ}
    (S : Finset (Fin k → ℕ)) (T : (Fin k → ℕ) → Finset ℕ)
    (N M : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (lo hi : (Fin k → ℕ) → ℝ)
    (hprime : ∀ x ∈ S, ∀ i, (x i).Prime)
    (hprod : ∀ x ∈ S, (∏ i, x i) ≤ M)
    (horder : ∀ x ∈ S, lo x ≤ hi x)
    (hband : ∀ x ∈ S, ∀ p ∈ T x, lo x ≤ (p : ℝ) ∧ (p : ℝ) ≤ hi x)
    (hwidth : ∀ x ∈ S, hi x - lo x ≤ a * N / ((∏ i, x i : ℕ) : ℝ)) :
    (∑ x ∈ S, ((T x).card : ℝ)) ≤
      (k.factorial : ℝ) * (a * N * (1 + Real.log (M : ℝ)) + M) := by
  have hinner : ∀ x ∈ S, ((T x).card : ℝ) ≤
      a * N * (((∏ i, x i : ℕ) : ℝ)⁻¹) + 1 := by
    intro x hx
    have hcount := sourceNatFinset_card_le_realInterval (T x) (lo x) (hi x)
      (horder x hx) (hband x hx)
    calc
      _ ≤ hi x - lo x + 1 := hcount
      _ ≤ a * N / ((∏ i, x i : ℕ) : ℝ) + 1 := add_le_add (hwidth x hx) le_rfl
      _ = _ := by rw [div_eq_mul_inv]
  have hrecip := sourcePrimeTuples_reciprocal_sum_le S M hprime hprod
  have hcard : (S.card : ℝ) ≤ (k.factorial : ℝ) * (M : ℝ) := by
    exact_mod_cast sourcePrimeTuples_card_le_product_upper S M hprime hprod
  calc
    _ ≤ ∑ x ∈ S, (a * N * (((∏ i, x i : ℕ) : ℝ)⁻¹) + 1) := Finset.sum_le_sum hinner
    _ = a * N * (∑ x ∈ S, ((∏ i, x i : ℕ) : ℝ)⁻¹) + (S.card : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ a * N * ((k.factorial : ℝ) * (1 + Real.log (M : ℝ))) +
        (k.factorial : ℝ) * M :=
      add_le_add (mul_le_mul_of_nonneg_left hrecip (by positivity)) hcard
    _ = _ := by ring

theorem sourcePrimeTuples_located_axis_card_le {k : ℕ}
    (S : Finset (Fin k → ℕ)) (T : (Fin k → ℕ) → Finset ℕ)
    (N M : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (lo hi : (Fin k → ℕ) → ℝ)
    (hprime : ∀ x ∈ S, ∀ i, (x i).Prime)
    (hprod : ∀ x ∈ S, (∏ i, x i) ≤ M)
    (horder : ∀ x ∈ S, lo x ≤ hi x)
    (hband : ∀ x ∈ S, ∀ p ∈ T x, lo x ≤ (p : ℝ) ∧ (p : ℝ) ≤ hi x)
    (hwidth : ∀ x ∈ S, hi x - lo x ≤ a * N / ((∏ i, x i : ℕ) : ℝ)) :
    ((S.sigma T).card : ℝ) ≤
      (k.factorial : ℝ) * (a * N * (1 + Real.log (M : ℝ)) + M) := by
  simpa only [Finset.card_sigma, Nat.cast_sum] using
    sourcePrimeTuples_located_axis_mass_le S T N M a ha lo hi hprime hprod horder hband hwidth

theorem sourcePrimeTuples_located_axis_log_target_le {k : ℕ}
    (S : Finset (Fin k → ℕ)) (T : (Fin k → ℕ) → Finset ℕ)
    (N M : ℕ) (a : ℝ) (ha : 0 ≤ a) (hMN : M ≤ N)
    (hlog : 1 ≤ Real.log (N : ℝ)) (lo hi : (Fin k → ℕ) → ℝ)
    (hprime : ∀ x ∈ S, ∀ i, (x i).Prime)
    (hprod : ∀ x ∈ S, (∏ i, x i) ≤ M)
    (horder : ∀ x ∈ S, lo x ≤ hi x)
    (hband : ∀ x ∈ S, ∀ p ∈ T x, lo x ≤ (p : ℝ) ∧ (p : ℝ) ≤ hi x)
    (hwidth : ∀ x ∈ S, hi x - lo x ≤ a * N / ((∏ i, x i : ℕ) : ℝ)) :
    (∑ x ∈ S, ((T x).card : ℝ)) ≤
      (2 * (k.factorial : ℝ)) * (a * N * Real.log (N : ℝ) + M) := by
  have hlogM : Real.log (M : ℝ) ≤ Real.log (N : ℝ) := by
    by_cases hM : M = 0
    · simp only [hM, Nat.cast_zero, Real.log_zero]
      linarith
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hM) (by exact_mod_cast hMN)
  have hL : 1 + Real.log (M : ℝ) ≤ 2 * Real.log (N : ℝ) := by linarith
  refine (sourcePrimeTuples_located_axis_mass_le S T N M a ha lo hi hprime hprod
    horder hband hwidth).trans ?_
  have hmain := mul_le_mul_of_nonneg_left hL (show 0 ≤ a * (N : ℝ) by positivity)
  have hbound : a * N * (1 + Real.log (M : ℝ)) + (M : ℝ) ≤
      2 * (a * N * Real.log (N : ℝ) + (M : ℝ)) := by
    nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ (M : ℝ))]
  calc
    _ ≤ (k.factorial : ℝ) * (2 * (a * N * Real.log (N : ℝ) + M)) :=
      mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)
    _ = _ := by ring

end GoldbachChowla
