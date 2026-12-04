import GoldbachChowla.Analytic.CommonGcdArithmetic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

/-! A finite support-preserving gcd/cofactor partition. Non-squarefree
terms are discarded only through the actual zero values of Moebius. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

private theorem common_squarefree_of_muR_ne_zero {d : ℕ} (hd : muR d ≠ 0) :
    Squarefree d := by
  apply ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp
  unfold muR at hd
  exact_mod_cast hd

theorem muR_sum_gcd_partition (b y : ℕ) (hb : 0 < b) (W : ℕ → ℝ) :
    (∑ d ∈ Finset.Icc 1 y, muR d * W d) =
      ∑ r ∈ b.divisors,
        ∑ u ∈ (Finset.Icc 1 (y / r)).filter (fun u => u.Coprime b),
          muR r * muR u * W (r * u) := by
  rw [Finset.sum_sigma']
  let i : ℕ → (Σ _ : ℕ, ℕ) := fun d => ⟨b.gcd d, d / b.gcd d⟩
  apply Finset.sum_bij_ne_zero (fun d _ _ => i d)
  · intro d hd hnonzero
    have hsf : Squarefree d :=
      common_squarefree_of_muR_ne_zero (mul_ne_zero_iff.mp hnonzero).1
    obtain ⟨hr, hcop, hmul⟩ := common_gcd_decomposition b d hb hsf
    have hrpos : 0 < b.gcd d := Nat.gcd_pos_of_pos_left d hb
    have hupos : 0 < d / b.gcd d := by
      apply Nat.pos_of_ne_zero
      intro hu
      rw [hu, mul_zero] at hmul
      have hdpos := (Finset.mem_Icc.mp hd).1
      omega
    apply Finset.mem_sigma.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨hr, hb.ne'⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hupos, ?_⟩, hcop⟩⟩
    apply (Nat.le_div_iff_mul_le hrpos).mpr
    simpa only [Nat.mul_comm] using hmul.le.trans (Finset.mem_Icc.mp hd).2
  · intro d hd hdn e he hen hsame
    have hprod := congrArg (fun p : Σ _ : ℕ, ℕ => p.1 * p.2) hsame
    change b.gcd d * (d / b.gcd d) = b.gcd e * (e / b.gcd e) at hprod
    simpa only [Nat.mul_div_cancel' (Nat.gcd_dvd_right b d),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right b e)] using hprod
  · intro p hp hnonzero
    rcases p with ⟨r, u⟩
    obtain ⟨hrmem, humem⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hurange, hcop⟩ := Finset.mem_filter.mp humem
    have hr : r ∣ b := (Nat.mem_divisors.mp hrmem).1
    have hrpos : 0 < r := Nat.pos_of_mem_divisors hrmem
    have hupos : 0 < u := (Finset.mem_Icc.mp hurange).1
    have hdmem : r * u ∈ Finset.Icc 1 y := by
      apply Finset.mem_Icc.mpr
      refine ⟨Nat.mul_pos hrpos hupos, ?_⟩
      have hh := (Nat.le_div_iff_mul_le hrpos).mp (Finset.mem_Icc.mp hurange).2
      simpa only [Nat.mul_comm] using hh
    have hnz : muR (r * u) * W (r * u) ≠ 0 := by
      rw [common_muR_cofactor b r u hr hcop]
      exact hnonzero
    refine ⟨r * u, hdmem, hnz, ?_⟩
    change (⟨b.gcd (r * u), (r * u) / b.gcd (r * u)⟩ : Σ _ : ℕ, ℕ) = ⟨r, u⟩
    rw [common_gcd_mul b r u hr hcop]
    simp only [Nat.mul_div_cancel_left _ hrpos]
  · intro d hd hnonzero
    have hsf : Squarefree d :=
      common_squarefree_of_muR_ne_zero (mul_ne_zero_iff.mp hnonzero).1
    obtain ⟨hr, hcop, hmul⟩ := common_gcd_decomposition b d hb hsf
    have hmu : muR d = muR (b.gcd d) * muR (d / b.gcd d) := by
      simpa only [hmul] using common_muR_cofactor b (b.gcd d) (d / b.gcd d) hr hcop
    change muR d * W d = muR (b.gcd d) * muR (d / b.gcd d) *
      W (b.gcd d * (d / b.gcd d))
    rw [hmul, hmu]

end GoldbachChowla
