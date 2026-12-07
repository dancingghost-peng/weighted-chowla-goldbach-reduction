import Mathlib.Tactic
import Mathlib.Combinatorics.Enumerative.Partition.Basic

open scoped BigOperators

namespace ShapeMoments

abbrev Shape := Multiset ℕ

def Parity (s : Shape) : ℝ := (-1) ^ s.card

noncomputable def parityDensity (τ : ℝ) (s : Shape) : ℝ := 1 + τ * Parity s

def Moments (T R : ℕ) (p : (k : ℕ) → Nat.Partition k → ℝ) (r : Shape → ℝ) : Prop :=
  ∀ s : Shape, (∀ a ∈ s, 0 < a) → s.sum ≤ R →
    (∑ t : Nat.Partition (T - s.sum), p _ t * r (s + t.parts)) = 1

theorem parityDensity_moments (T R : ℕ) (hRT : R + 2 ≤ T)
    (p : (k : ℕ) → Nat.Partition k → ℝ)
    (hnorm : ∀ k, 2 ≤ k → ∑ t : Nat.Partition k, p k t = 1)
    (hparity : ∀ k, 2 ≤ k → ∑ t : Nat.Partition k, p k t * Parity t.parts = 0)
    (τ : ℝ) : Moments T R p (parityDensity τ) := by
  intro s _ hs
  have hk : 2 ≤ T - s.sum := by omega
  simp only [parityDensity, Parity, Multiset.card_add, pow_add]
  simp_rw [mul_add, mul_one]
  rw [Finset.sum_add_distrib]
  have he :
      (∑ t : Nat.Partition (T - s.sum), p _ t * (τ * ((-1 : ℝ) ^ s.card *
          (-1) ^ t.parts.card))) =
      (τ * (-1 : ℝ) ^ s.card) * ∑ t : Nat.Partition (T - s.sum),
          p _ t * (-1 : ℝ) ^ t.parts.card := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [he, hnorm _ hk]
  have hzero := hparity _ hk
  unfold Parity at hzero
  rw [hzero, mul_zero, add_zero]

private theorem card_le_sum_pos (s : Shape) (h : ∀ a ∈ s, 0 < a) : s.card ≤ s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | @cons a s ih =>
    have ha := h a (by simp)
    have htail : ∀ x ∈ s, 0 < x := fun x hx => h x (by simp [hx])
    simpa only [Multiset.card_cons, Multiset.sum_cons] using
      (show s.card + 1 ≤ a + s.sum by have := ih htail; omega)

private theorem other_tail_card {k : ℕ} (hk : 2 ≤ k) (t : Nat.Partition k)
    (hne : t ≠ Nat.Partition.indiscrete k) : 2 ≤ t.parts.card := by
  by_contra! hc
  have hcp : 0 < t.parts.card := by
    by_contra! hz
    have hz' : t.parts.card = 0 := by omega
    have hz'' := Multiset.card_eq_zero.mp hz'
    have ht := t.parts_sum
    simp [hz''] at ht
    omega
  have h1 : t.parts.card = 1 := by omega
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp h1
  have hsum := t.parts_sum
  simp [ha] at hsum
  apply hne
  apply Nat.Partition.ext
  simp [ha, hsum, show k ≠ 0 by omega]

/-- Actual partition rows are triangular below the all-ones state. -/
theorem agree_of_all_short_moments (T : ℕ)
    (p : (k : ℕ) → Nat.Partition k → ℝ)
    (hp : ∀ k, 2 ≤ k → p k (Nat.Partition.indiscrete k) ≠ 0)
    (r u : Shape → ℝ) (hr : Moments T (T - 2) p r) (hu : Moments T (T - 2) p u)
    (hbase : r (Multiset.replicate T 1) = u (Multiset.replicate T 1))
    (s : Shape) (hs : ∀ a ∈ s, 0 < a) (hmass : s.sum = T) : r s = u s := by
  classical
  generalize hm : T - s.card = n
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases hall : ∀ a ∈ s, a = 1
    · have he := Multiset.eq_replicate_card.mpr hall
      have hn : s.card = T := by
        rw [he, Multiset.sum_replicate, nsmul_eq_mul, mul_one] at hmass
        exact hmass
      rw [he, hn, hbase]
    · push Not at hall
      obtain ⟨a, ha, ha1⟩ := hall
      obtain ⟨s0, hsplit⟩ := Multiset.exists_cons_of_mem ha
      have ha2 : 2 ≤ a := by have := hs a ha; omega
      have hpos0 : ∀ x ∈ s0, 0 < x := by
        intro x hx
        exact hs x (by simp [hsplit, hx])
      have hsum0 : a + s0.sum = T := by simpa [hsplit] using hmass
      have hrow : s0.sum ≤ T - 2 := by omega
      let k := T - s0.sum
      have hk : 2 ≤ k := by dsimp [k]; omega
      have hka : k = a := by dsimp [k]; omega
      let pivot := Nat.Partition.indiscrete k
      have hsp : s0 + pivot.parts = s := by
        rw [show pivot.parts = {k} from Nat.Partition.indiscrete_parts (by omega)]
        rw [hka, hsplit, add_comm, Multiset.singleton_add]
      have hz : (∑ t : Nat.Partition k, p k t * (r (s0 + t.parts) - u (s0 + t.parts))) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        have hr0 := hr s0 hpos0 hrow
        have hu0 := hu s0 hpos0 hrow
        change (∑ t : Nat.Partition k, p k t * r (s0 + t.parts)) = 1 at hr0
        change (∑ t : Nat.Partition k, p k t * u (s0 + t.parts)) = 1 at hu0
        rw [hr0, hu0, sub_self]
      have hpivot :
          (∑ t : Nat.Partition k, p k t * (r (s0 + t.parts) - u (s0 + t.parts))) =
          p k pivot * (r (s0 + pivot.parts) - u (s0 + pivot.parts)) := by
        apply Finset.sum_eq_single pivot
        · intro t _ ht
          have hmass' : (s0 + t.parts).sum = T := by
            rw [Multiset.sum_add, t.parts_sum, hka]
            omega
          have hpos' : ∀ x ∈ s0 + t.parts, 0 < x := by
            intro x hx
            rcases Multiset.mem_add.mp hx with hx | hx
            · exact hpos0 x hx
            · exact t.parts_pos hx
          have hlen : s.card < (s0 + t.parts).card := by
            have ht2 := other_tail_card hk t ht
            rw [Multiset.card_add, hsplit, Multiset.card_cons]
            omega
          have hlen' : (s0 + t.parts).card ≤ T :=
            hmass' ▸ card_le_sum_pos _ hpos'
          have hlt : T - (s0 + t.parts).card < n := by omega
          rw [ih _ hlt _ hpos' hmass' rfl, sub_self, mul_zero]
        · simp
      rw [hpivot, hsp] at hz
      have hh : r s - u s = 0 := (mul_eq_zero.mp hz).resolve_left (hp _ hk)
      exact sub_eq_zero.mp hh

/-- Rigidity for any normalized remainder law with even/odd balance and a nonzero one-part atom. -/
theorem rigidity (T : ℕ) (hT : 2 ≤ T) (p : (k : ℕ) → Nat.Partition k → ℝ)
    (hp : ∀ k, 2 ≤ k → p k (Nat.Partition.indiscrete k) ≠ 0)
    (hnorm : ∀ k, 2 ≤ k → ∑ t : Nat.Partition k, p k t = 1)
    (hparity : ∀ k, 2 ≤ k → ∑ t : Nat.Partition k, p k t * Parity t.parts = 0)
    (r : Shape → ℝ) (hr : Moments T (T - 2) p r) :
    ∃ τ : ℝ, ∀ s : Shape, (∀ x ∈ s, 0 < x) → s.sum = T → r s = parityDensity τ s := by
  let b : Shape := Multiset.replicate T 1
  let τ := (r b - 1) / Parity b
  have he : Parity b ≠ 0 := by unfold Parity; positivity
  have hb : r b = parityDensity τ b := by
    unfold parityDensity τ
    rw [div_mul_cancel₀ _ he]
    ring
  exact ⟨τ, fun s hpos hs =>
    agree_of_all_short_moments T p hp r _ hr
      (parityDensity_moments T (T - 2) (by omega) p hnorm hparity τ) hb s hpos hs⟩

theorem zero_one_part_forces_even (T : ℕ) (τ : ℝ)
    (h : parityDensity τ ({T} : Shape) = 0) : τ = 1 := by
  simp [parityDensity, Parity] at h
  linarith

/-- Box-constrained weak duality written directly in terms of row coefficients. -/
theorem dual_lower_bound {I J : Type*} (rows : Finset I) (cols : Finset J)
    (A : I → J → ℝ) (y : I → ℝ) (z g r u : J → ℝ)
    (hrow : ∀ i ∈ rows, ∑ j ∈ cols, A i j * r j = 1)
    (hcoef : ∀ j ∈ cols, (∑ i ∈ rows, A i j * y i) - z j ≤ g j)
    (hpos : ∀ j ∈ cols, 0 ≤ r j) (hcap : ∀ j ∈ cols, r j ≤ u j)
    (hz : ∀ j ∈ cols, 0 ≤ z j) :
    (∑ i ∈ rows, y i) - (∑ j ∈ cols, u j * z j) ≤ ∑ j ∈ cols, g j * r j := by
  have he : (∑ j ∈ cols, (∑ i ∈ rows, A i j * y i) * r j) = ∑ i ∈ rows, y i := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    calc
      _ = y i * ∑ j ∈ cols, A i j * r j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = y i := by rw [hrow i hi, mul_one]
  calc
    _ ≤ (∑ i ∈ rows, y i) - ∑ j ∈ cols, z j * r j := by
      apply sub_le_sub_left
      apply Finset.sum_le_sum
      intro j hj
      rw [mul_comm (u j)]
      exact mul_le_mul_of_nonneg_left (hcap j hj) (hz j hj)
    _ = ∑ j ∈ cols, ((∑ i ∈ rows, A i j * y i) - z j) * r j := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, he]
    _ ≤ _ := Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hcoef j hj) (hpos j hj)


/-- Cycle-index mass in terms of the multiplicities of a partition's parts. -/
noncomputable def cycleWeight (k : ℕ) (t : Nat.Partition k) : ℝ :=
  ∏ a ∈ t.parts.toFinset, 1 / ((a : ℝ) ^ (t.parts.count a) * (t.parts.count a).factorial)

theorem cycleWeight_one_part (k : ℕ) (hk : k ≠ 0) :
    cycleWeight k (Nat.Partition.indiscrete k) = 1 / (k : ℝ) := by
  simp [cycleWeight, Nat.Partition.indiscrete_parts hk]

/-- The partition proof specialized to the paper's explicit cycle-index weights. -/
theorem rigidity_cycle_weight (T : ℕ) (hT : 2 ≤ T)
    (hnorm : ∀ k, 2 ≤ k → ∑ t : Nat.Partition k, cycleWeight k t = 1)
    (hparity : ∀ k, 2 ≤ k → ∑ t : Nat.Partition k, cycleWeight k t * Parity t.parts = 0)
    (r : Shape → ℝ) (hr : Moments T (T - 2) cycleWeight r) :
    ∃ τ : ℝ, ∀ s : Shape, (∀ x ∈ s, 0 < x) → s.sum = T → r s = parityDensity τ s := by
  refine rigidity T hT cycleWeight ?_ hnorm hparity r hr
  intro k hk
  rw [cycleWeight_one_part k (by omega)]
  positivity

theorem kernel_bracket_nonneg {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hprod : u * v = z ^ 2) :
    0 ≤ (1 + u) * (1 + v) - (1 + z) ^ 2 := by
  have hsq : (2 * z) ^ 2 ≤ (u + v) ^ 2 := by nlinarith [sq_nonneg (u - v)]
  have hsum : 2 * z ≤ u + v := by
    by_contra! hbad
    have hgap : 0 < (2 * z - (u + v)) * (2 * z + (u + v)) :=
      mul_pos (sub_pos.mpr hbad) (by linarith only [hbad, hu, hv])
    nlinarith
  nlinarith

end ShapeMoments

