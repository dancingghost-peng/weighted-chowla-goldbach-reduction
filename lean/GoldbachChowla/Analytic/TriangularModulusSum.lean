import GoldbachChowla.Analytic.TriangularModuli

/-! Exact finite fibers of the modulus `lcm(b^2,d)` and the resulting
nonnegative divisor-weighted majorant. No unit restriction or arithmetic
distribution estimate enters these finite counting identities. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

set_option maxHeartbeats 1000000 in
theorem triangularModulus_sum_fiberwise (B D : ℕ) (E : ℕ → ℝ) :
    (∑ b ∈ Finset.Icc 1 B,
      ∑ d ∈ (Finset.Icc 1 D).filter Squarefree, E ((b ^ 2).lcm d)) =
        ∑ q ∈ Finset.Icc 1 (B ^ 2 * D),
          ((triangularModulusPairs B D q).card : ℝ) * E q := by
  let S : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 B).product (Finset.Icc 1 D)).filter (fun bd => Squarefree bd.2)
  have hproduct :
      (∑ b ∈ Finset.Icc 1 B,
        ∑ d ∈ (Finset.Icc 1 D).filter Squarefree, E ((b ^ 2).lcm d)) =
          ∑ bd ∈ S, E ((bd.1 ^ 2).lcm bd.2) := by
    symm
    dsimp only [S]
    rw [Finset.sum_filter]
    calc
      _ = ∑ b ∈ Finset.Icc 1 B, ∑ d ∈ Finset.Icc 1 D,
          if Squarefree d then E ((b ^ 2).lcm d) else 0 :=
        Finset.sum_product (Finset.Icc 1 B) (Finset.Icc 1 D)
          (fun bd : ℕ × ℕ => if Squarefree bd.2 then E ((bd.1 ^ 2).lcm bd.2) else 0)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.sum_filter]
  have hmap : ∀ bd ∈ S, (bd.1 ^ 2).lcm bd.2 ∈ Finset.Icc 1 (B ^ 2 * D) := by
    intro bd hbd
    obtain ⟨hbox, hsf⟩ := Finset.mem_filter.mp hbd
    obtain ⟨hb, hd⟩ := Finset.mem_product.mp hbox
    have hbpos : 0 < bd.1 := (Finset.mem_Icc.mp hb).1
    have hdpos : 0 < bd.2 := (Finset.mem_Icc.mp hd).1
    have hqpos : 0 < (bd.1 ^ 2).lcm bd.2 :=
      Nat.pos_of_ne_zero (Nat.lcm_ne_zero (pow_ne_zero 2 hbpos.ne') hdpos.ne')
    have hpair : bd ∈ triangularModulusPairs B D ((bd.1 ^ 2).lcm bd.2) :=
      Finset.mem_filter.mpr ⟨hbox, hsf, rfl⟩
    exact Finset.mem_Icc.mpr ⟨hqpos,
      triangularModulusPairs_modulus_le B D ((bd.1 ^ 2).lcm bd.2) bd.1 bd.2 hpair⟩
  have hfiber (q : ℕ) :
      S.filter (fun bd => (bd.1 ^ 2).lcm bd.2 = q) = triangularModulusPairs B D q := by
    ext bd
    simp only [S, triangularModulusPairs, Finset.mem_filter, and_assoc]
  calc
    _ = ∑ bd ∈ S, E ((bd.1 ^ 2).lcm bd.2) := hproduct
    _ = ∑ q ∈ Finset.Icc 1 (B ^ 2 * D),
        ∑ bd ∈ S.filter (fun bd => (bd.1 ^ 2).lcm bd.2 = q), E q :=
      (Finset.sum_fiberwise_of_maps_to' hmap E).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q _
      rw [hfiber]
      simp only [Finset.sum_const, nsmul_eq_mul]

theorem triangularModulus_sum_le_divisor_weight (B D : ℕ) (E : ℕ → ℝ)
    (hE : ∀ q, 0 ≤ E q) :
    (∑ b ∈ Finset.Icc 1 B,
      ∑ d ∈ (Finset.Icc 1 D).filter Squarefree, E ((b ^ 2).lcm d)) ≤
        ∑ q ∈ Finset.Icc 1 (B ^ 2 * D), (q.divisors.card : ℝ) * E q := by
  rw [triangularModulus_sum_fiberwise]
  apply Finset.sum_le_sum
  intro q _
  apply mul_le_mul_of_nonneg_right _ (hE q)
  exact_mod_cast triangularModulusPairs_card_le B D q

theorem triangularModulus_sum_le_divisor_weight_comm (B D : ℕ) (E : ℕ → ℝ)
    (hE : ∀ q, 0 ≤ E q) :
    (∑ d ∈ (Finset.Icc 1 D).filter Squarefree,
      ∑ b ∈ Finset.Icc 1 B, E ((b ^ 2).lcm d)) ≤
        ∑ q ∈ Finset.Icc 1 (B ^ 2 * D), (q.divisors.card : ℝ) * E q := by
  rw [Finset.sum_comm]
  exact triangularModulus_sum_le_divisor_weight B D E hE

end GoldbachChowla
