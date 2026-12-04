import GoldbachChowla.Reflection.Definitions
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Exact adapter from the two Goldston--Yildirim partial sums to the actual
center coefficient. The finite identity is unconditional. The subsequent
error transfer keeps the two partial-sum bounds as explicit premises; this
file does not prove the classical GY estimates or their uniform ranges. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

def gyUnitDivisors (x N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 x).filter (fun d => d.Coprime N)

def gyMassPartial (x N : ℕ) : ℝ :=
  ∑ d ∈ gyUnitDivisors x N, muR d / (Nat.totient d : ℝ)

def gyLogPartial (x N : ℕ) : ℝ :=
  ∑ d ∈ gyUnitDivisors x N,
    (muR d / (Nat.totient d : ℝ)) * Real.log ((x : ℝ) / (d : ℝ))

theorem unitModuli_eq_gyUnitDivisors (K N : ℕ) (hK : 1 ≤ K) :
    unitModuli K N = gyUnitDivisors (K-1) N := by
  ext d
  simp only [unitModuli, gyUnitDivisors, Finset.mem_filter,
    Finset.mem_Ico, Finset.mem_Icc]
  omega

/-- This uses x = K - 1 literally, with no rounded logarithm or endpoint change. -/
theorem centerCoefficient_eq_gy_partial_sums (K N : ℕ) (hK : 2 ≤ K) :
    centerCoefficient K N =
      Real.log ((K-1 : ℕ) : ℝ) * gyMassPartial (K-1) N - gyLogPartial (K-1) N := by
  unfold centerCoefficient gyMassPartial gyLogPartial
  rw [unitModuli_eq_gyUnitDivisors K N (by omega),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have hdpos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  have hxpos : 0 < K-1 := by omega
  have hxne : ((K-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hxpos)
  have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hdpos)
  rw [Real.log_div hxne hdne]
  ring

/-- Supply actual estimates for the mass sum and logarithmic sum here.
No claim of a GY theorem is hidden in this finite error calculation. -/
theorem centerCoefficient_error_of_gy_bounds
    (K N : ℕ) (hK : 2 ≤ K) (S e₀ e₁ : ℝ)
    (h₀ : |gyMassPartial (K-1) N| ≤ e₀)
    (h₁ : |gyLogPartial (K-1) N - S| ≤ e₁) :
    |centerCoefficient K N + S| ≤ |Real.log ((K-1 : ℕ) : ℝ)| * e₀ + e₁ := by
  calc
    |centerCoefficient K N + S| =
        |Real.log ((K-1 : ℕ) : ℝ) * gyMassPartial (K-1) N -
          (gyLogPartial (K-1) N - S)| := by
      rw [centerCoefficient_eq_gy_partial_sums K N hK]
      congr 1
      ring
    _ ≤ |Real.log ((K-1 : ℕ) : ℝ) * gyMassPartial (K-1) N| +
        |gyLogPartial (K-1) N - S| := abs_sub _ _
    _ = |Real.log ((K-1 : ℕ) : ℝ)| * |gyMassPartial (K-1) N| +
        |gyLogPartial (K-1) N - S| := by rw [abs_mul]
    _ ≤ |Real.log ((K-1 : ℕ) : ℝ)| * e₀ + e₁ :=
      add_le_add (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _)) h₁

theorem eventually_centerCoefficient_error_of_gy_bounds
    (K : ℕ → ℕ) (S e₀ e₁ : ℕ → ℝ)
    (hK : EventuallyEven (fun N => 2 ≤ K N))
    (h₀ : EventuallyEven (fun N => |gyMassPartial (K N-1) N| ≤ e₀ N))
    (h₁ : EventuallyEven (fun N => |gyLogPartial (K N-1) N - S N| ≤ e₁ N)) :
    EventuallyEven (fun N =>
      |centerCoefficient (K N) N + S N| ≤
        |Real.log ((K N-1 : ℕ) : ℝ)| * e₀ N + e₁ N) := by
  obtain ⟨N₀, hall⟩ := EventuallyEven.and (EventuallyEven.and hK h₀) h₁
  refine ⟨N₀, ?_⟩
  intro N hN he
  obtain ⟨⟨hk, hzero⟩, hone⟩ := hall N hN he
  exact centerCoefficient_error_of_gy_bounds (K N) N hk (S N) (e₀ N) (e₁ N)
    hzero hone

end GoldbachChowla
