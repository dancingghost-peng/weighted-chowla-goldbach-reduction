import GoldbachChowla.Certificate.IntegerChecker
import Mathlib.Data.List.Range

/-! Coverage of the actual integer parent enumerator. The hypotheses below
describe ordered mesh prefixes geometrically and imply every recursive bound. -/

set_option autoImplicit false

namespace GoldbachChowla.Certificate

theorem length_mul_le_sum_of_lower (j : ℕ) (l : List ℕ)
    (hl : ∀ a ∈ l, j ≤ a) : l.length * j ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hl a (by simp)
    have ht := ih (fun b hb => hl b (by simp [hb]))
    simp only [List.length_cons, List.sum_cons]
    nlinarith

theorem head_le_getLastD_of_pairwise (j : ℕ) (l : List ℕ)
    (h : (j :: l).Pairwise (· ≤ ·)) : j ≤ (j :: l).getLastD 0 := by
  have hm : (j :: l).getLastD 0 ∈ j :: l := by
    simpa only [List.getLastD_cons] using
      (List.getLastD_mem_cons (l := l) (a := j))
  rcases List.mem_cons.mp hm with heq | hmem
  · omega
  · exact (List.pairwise_cons.mp h).1 _ hmem

theorem tail_getLastD_le_cons (j : ℕ) (l : List ℕ) :
    l.getLastD 0 ≤ (j :: l).getLastD 0 := by
  cases l with
  | nil => simp
  | cons a l => simp

/-- Every ordered suffix satisfying the final geometric budget is reached
from its prefix by the actual recursive ranges. -/
theorem enumerateAux_covers (n r : ℕ) (p u : List ℕ)
    (hlen : u.length = r) (horder : u.Pairwise (· ≤ ·))
    (hfirst : ∀ a ∈ u, p.getLastD (n / 8) ≤ a)
    (hbudget : p.sum + u.sum + u.getLastD 0 < n) :
    p ++ u ∈ enumerateAux n r p := by
  induction r generalizing p u with
  | zero =>
    have hu : u = [] := List.length_eq_zero_iff.mp hlen
    subst u
    simp [enumerateAux]
  | succ r ih =>
    cases u with
    | nil => simp at hlen
    | cons j u =>
      have hlen' : u.length = r := by simpa using hlen
      obtain ⟨hj, htail⟩ := List.pairwise_cons.mp horder
      have hprefix : p.sum < n := by
        have h := hbudget
        simp only [List.sum_cons] at h
        omega
      have hjfirst : p.getLastD (n / 8) ≤ j := hfirst j (by simp)
      have hsum := length_mul_le_sum_of_lower j u hj
      have hlast := head_le_getLastD_of_pairwise j u horder
      have hjbound : j * (r + 2) ≤ n - p.sum - 1 := by
        rw [hlen'] at hsum
        simp only [List.sum_cons] at hbudget
        have htotal : p.sum + j * (r + 2) < n := by nlinarith
        omega
      have hjupper : j ≤ (n - p.sum - 1) / (r + 2) :=
        (Nat.le_div_iff_mul_le (by omega)).mpr hjbound
      have hjrange : j ∈ List.range' (p.getLastD (n / 8))
          ((n - p.sum - 1) / (r + 2) + 1 - p.getLastD (n / 8)) := by
        rw [List.mem_range'_1]
        omega
      rw [enumerateAux, if_pos hprefix]
      apply List.mem_flatMap.mpr
      refine ⟨j, hjrange, ?_⟩
      have hbudget' : (p ++ [j]).sum + u.sum + u.getLastD 0 < n := by
        have hle := tail_getLastD_le_cons j u
        simp only [List.sum_append, List.sum_cons, List.sum_nil] at *
        omega
      have hfirst' : ∀ a ∈ u, (p ++ [j]).getLastD (n / 8) ≤ a := by
        intro a ha
        simpa only [List.getLastD_concat] using hj a ha
      simpa only [List.append_assoc, List.singleton_append] using
        ih (p ++ [j]) u hlen' htail hfirst' hbudget'

/-- An intrinsic ordered-prefix criterion for coverage. Equal integer
coordinates are permitted. The strict budget includes the dependent last
coordinate and is precisely what supplies the extra denominator term. -/
theorem enumerateParents_covers (k n : ℕ) (t : List ℕ)
    (hlen : t.length = k - 1) (horder : t.Pairwise (· ≤ ·))
    (hrough : ∀ a ∈ t, n / 8 ≤ a)
    (hbudget : t.sum + t.getLastD 0 < n) :
    t ∈ enumerateParents k n := by
  simpa only [enumerateParents, List.nil_append, List.sum_nil, Nat.zero_add,
    List.getLastD_nil] using enumerateAux_covers n (k - 1) [] t hlen horder hrough
      (by simpa only [List.sum_nil, Nat.zero_add] using hbudget)

end GoldbachChowla.Certificate
