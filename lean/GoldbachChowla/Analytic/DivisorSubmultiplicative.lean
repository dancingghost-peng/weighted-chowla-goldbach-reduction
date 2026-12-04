import GoldbachChowla.Analytic.DivisorSecondMoment
import Mathlib.Algebra.GCDMonoid.Basic

/-! A finite divisor injection gives the submultiplicative divisor-count
bound needed for discarding actual square-divisor terms. -/

set_option autoImplicit false
noncomputable section

namespace GoldbachChowla

theorem divisors_card_mul_le (m n : ℕ) :
    (m * n).divisors.card ≤ m.divisors.card * n.divisors.card := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun d : ℕ => (d.gcd m, d / d.gcd m))
  · intro d hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hsplit : d.gcd m * (d / d.gcd m) = d :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left d m)
    have hcofactor : d / d.gcd m ∣ n := by
      apply Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_left m hdpos)
      rw [hsplit]
      exact dvd_gcd_mul_of_dvd_mul (Nat.mem_divisors.mp hd).1
    exact Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d m, hm⟩,
        Nat.mem_divisors.mpr ⟨hcofactor, hn⟩⟩
  · intro d hd e he hpair
    have hgcd : d.gcd m = e.gcd m := congrArg Prod.fst hpair
    have hquot : d / d.gcd m = e / e.gcd m := congrArg Prod.snd hpair
    calc
      d = d.gcd m * (d / d.gcd m) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d m)).symm
      _ = e.gcd m * (e / e.gcd m) := congrArg₂ (· * ·) hgcd hquot
      _ = e := Nat.mul_div_cancel' (Nat.gcd_dvd_left e m)

theorem divisorCountAF_mul_le (m n : ℕ) :
    divisorCountAF (m * n) ≤ divisorCountAF m * divisorCountAF n := by
  change ((m * n).divisors.card : ℝ) ≤ (m.divisors.card : ℝ) * n.divisors.card
  exact_mod_cast divisors_card_mul_le m n

theorem divisorCountAF_square_mul_le (b u : ℕ) :
    divisorCountAF (b ^ 2 * u) ≤ (divisorCountAF b) ^ 2 * divisorCountAF u := by
  calc
    _ ≤ divisorCountAF (b ^ 2) * divisorCountAF u := divisorCountAF_mul_le _ _
    _ ≤ (divisorCountAF b) ^ 2 * divisorCountAF u := by
      apply mul_le_mul_of_nonneg_right _ (divisorCountAF_nonneg u)
      simpa only [pow_two] using divisorCountAF_mul_le b b

end GoldbachChowla
