import GoldbachChowla.Analytic.TriangularTail
import GoldbachChowla.Analytic.TriangularTruncationCount
import GoldbachChowla.Analytic.CommonCoefficientRange
import GoldbachChowla.Source.FiniteMass

/-! A finite error bound for truncating the actual square-divisor
expansion on the unchanged triangular tail domain. The source and every
logarithmic factor remain the actual finite arithmetic expressions. -/

set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace GoldbachChowla

def squareTruncatedTail (F : Source) (K N B : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 ((N - 1) / K), muR d *
    ∑ m ∈ (Finset.Ico 1 N).filter (fun m => K * d ≤ m ∧ d ∣ m),
      F N (N - m) * squareMoebiusTruncation m B * Real.log ((m / d : ℕ) : ℝ)

private theorem triangularTruncation_abs_muR_le_one (n : ℕ) : |muR n| ≤ 1 := by
  unfold muR
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

theorem largeTail_sub_squareTruncatedTail_bound (F : Source) (K N B : ℕ)
    (hK : 0 < K) (hB : 0 < B) (A : ℝ) (hA : 0 ≤ A)
    (hF : ∀ n ∈ Finset.Ico 1 N, |F N n| ≤ A) :
    |largeTail F K N - squareTruncatedTail F K N B| ≤
      A * Real.log N *
        ((N : ℝ) * (1 + Real.log N) * threeHalvesPSeries ^ 4 / Real.sqrt B) := by
  have hdiff : largeTail F K N - squareTruncatedTail F K N B =
      ∑ d ∈ Finset.Icc 1 ((N - 1) / K),
        ∑ m ∈ (Finset.Ico 1 N).filter (fun m => K * d ≤ m ∧ d ∣ m),
          muR d * F N (N - m) * (muR m ^ 2 - squareMoebiusTruncation m B) *
            Real.log ((m / d : ℕ) : ℝ) := by
    rw [largeTail_triangular F K N hK]
    unfold squareTruncatedTail
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring
  have hpoint (d : ℕ) (hd : d ∈ Finset.Icc 1 ((N - 1) / K))
      (m : ℕ) (hm : m ∈ (Finset.Ico 1 N).filter (fun m => K * d ≤ m ∧ d ∣ m)) :
      |muR d * F N (N - m) * (muR m ^ 2 - squareMoebiusTruncation m B) *
        Real.log ((m / d : ℕ) : ℝ)| ≤
        (A * Real.log N) * ((squareRootsAbove m B).card : ℝ) := by
    obtain ⟨hmrange, _, hdm⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmN⟩ := Finset.mem_Ico.mp hmrange
    have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
    have hquotpos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm1 hdm) hdpos
    have href : N - m ∈ Finset.Ico 1 N := by
      apply Finset.mem_Ico.mpr
      constructor <;> omega
    have hlog : |Real.log ((m / d : ℕ) : ℝ)| ≤ Real.log N := by
      rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
      apply Real.log_le_log
      · exact_mod_cast hquotpos
      · exact_mod_cast (Nat.div_le_self m d).trans hmN.le
    have hfirst := mul_le_mul (triangularTruncation_abs_muR_le_one d) (hF (N - m) href)
      (abs_nonneg (F N (N - m))) zero_le_one
    have hsecond := mul_le_mul hfirst
      (muR_sq_sub_squareMoebiusTruncation_abs_le m B hm1)
      (abs_nonneg (muR m ^ 2 - squareMoebiusTruncation m B))
      (mul_nonneg zero_le_one hA)
    have hthird := mul_le_mul hsecond hlog
      (abs_nonneg (Real.log ((m / d : ℕ) : ℝ)))
      (mul_nonneg (mul_nonneg zero_le_one hA) (Nat.cast_nonneg ((squareRootsAbove m B).card)))
    calc
      _ = |muR d| * |F N (N - m)| *
          |muR m ^ 2 - squareMoebiusTruncation m B| *
            |Real.log ((m / d : ℕ) : ℝ)| := by simp only [abs_mul]
      _ ≤ 1 * A * ((squareRootsAbove m B).card : ℝ) * Real.log N := hthird
      _ = _ := by ring
  rw [hdiff]
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 ((N - 1) / K),
        |∑ m ∈ (Finset.Ico 1 N).filter (fun m => K * d ≤ m ∧ d ∣ m),
          muR d * F N (N - m) * (muR m ^ 2 - squareMoebiusTruncation m B) *
            Real.log ((m / d : ℕ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 ((N - 1) / K),
        ∑ m ∈ (Finset.Ico 1 N).filter (fun m => K * d ≤ m ∧ d ∣ m),
          |muR d * F N (N - m) * (muR m ^ 2 - squareMoebiusTruncation m B) *
            Real.log ((m / d : ℕ) : ℝ)| :=
      Finset.sum_le_sum (fun d _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ d ∈ Finset.Icc 1 ((N - 1) / K),
        ∑ m ∈ (Finset.Ico 1 N).filter (fun m => K * d ≤ m ∧ d ∣ m),
          (A * Real.log N) * ((squareRootsAbove m B).card : ℝ) :=
      Finset.sum_le_sum (fun d hd => Finset.sum_le_sum (hpoint d hd))
    _ = ∑ d ∈ Finset.Icc 1 ((N - 1) / K),
        (A * Real.log N) *
          ∑ m ∈ (Finset.Ico 1 N).filter (fun m => K * d ≤ m ∧ d ∣ m),
            ((squareRootsAbove m B).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro d _
      exact (Finset.mul_sum _ _ _).symm
    _ = (A * Real.log N) *
        ∑ d ∈ Finset.Icc 1 ((N - 1) / K),
          ∑ m ∈ (Finset.Ico 1 N).filter (fun m => K * d ≤ m ∧ d ∣ m),
            ((squareRootsAbove m B).card : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (triangularSquareRootsAbove_count_le K N B hB)
      (mul_nonneg hA (Real.log_natCast_nonneg N))

theorem actualSource_sub_squareTruncatedTail_bound (s : Shell) (K N B : ℕ)
    (hK : 0 < K) (hB : 0 < B) (hL : 1 ≤ Real.log (N : ℝ)) :
    |largeTail (actualSource s) K N - squareTruncatedTail (actualSource s) K N B| ≤
      2 * sourceUniformConstant * threeHalvesPSeries ^ 4 *
        (N : ℝ) * (Real.log N) ^ 3 / Real.sqrt B := by
  have hC : 0 ≤ sourceUniformConstant := sourceUniformConstant_pos.le
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hA : 0 ≤ sourceUniformConstant * Real.log N := mul_nonneg hC hlog
  have hF : ∀ n ∈ Finset.Ico 1 N,
      |actualSource s N n| ≤ sourceUniformConstant * Real.log N := by
    intro n hn
    simpa only [sourceUniformConstant, mul_comm] using
      actualSource_abs_le_uniform_log_target s N n hn
  have hbase := largeTail_sub_squareTruncatedTail_bound (actualSource s) K N B hK hB
    (sourceUniformConstant * Real.log N) hA hF
  calc
    _ ≤ (sourceUniformConstant * Real.log N) * Real.log N *
        ((N : ℝ) * (1 + Real.log N) * threeHalvesPSeries ^ 4 / Real.sqrt B) := hbase
    _ ≤ (sourceUniformConstant * Real.log N) * Real.log N *
        ((N : ℝ) * (2 * Real.log N) * threeHalvesPSeries ^ 4 / Real.sqrt B) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA hlog)
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg B)
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg threeHalvesPSeries_pos.le 4)
      exact mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log (N : ℝ) ≤ 2 * Real.log N)
        (Nat.cast_nonneg N)
    _ = _ := by ring

theorem actualSource_squareTruncation_nat_precision (s : Shell) (p K N : ℕ)
    (hK : 0 < K) (hL : 1 ≤ Real.log (N : ℝ)) :
    |largeTail (actualSource s) K N -
      squareTruncatedTail (actualSource s) K N (commonTruncation (2 * (p + 4)) N)| ≤
        (2 * sourceUniformConstant * threeHalvesPSeries ^ 4) * (N : ℝ) /
          (Real.log N) ^ (p + 1) := by
  let L : ℝ := Real.log (N : ℝ)
  let B : ℕ := commonTruncation (2 * (p + 4)) N
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hB : 0 < B := by
    change 0 < Nat.ceil (L ^ (2 * (p + 4)))
    exact Nat.ceil_pos.mpr (pow_pos hLpos _)
  have hroot : L ^ (p + 4) ≤ Real.sqrt (B : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    change (L ^ (p + 4)) ^ 2 ≤ ((Nat.ceil (L ^ (2 * (p + 4))) : ℕ) : ℝ)
    rw [← pow_mul, Nat.mul_comm (p + 4) 2]
    exact Nat.le_ceil _
  have hnum : 0 ≤ 2 * sourceUniformConstant * threeHalvesPSeries ^ 4 *
      (N : ℝ) * L ^ 3 :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) sourceUniformConstant_pos.le)
          (pow_nonneg threeHalvesPSeries_pos.le 4))
        (Nat.cast_nonneg N))
      (pow_nonneg hLpos.le 3)
  have hpow : L ^ (p + 4) = L ^ (p + 1) * L ^ 3 := by
    rw [show p + 4 = (p + 1) + 3 by omega, pow_add]
  calc
    _ ≤ 2 * sourceUniformConstant * threeHalvesPSeries ^ 4 *
        (N : ℝ) * L ^ 3 / Real.sqrt (B : ℝ) :=
      actualSource_sub_squareTruncatedTail_bound s K N B hK hB hL
    _ ≤ 2 * sourceUniformConstant * threeHalvesPSeries ^ 4 *
        (N : ℝ) * L ^ 3 / L ^ (p + 4) :=
      div_le_div_of_nonneg_left hnum (pow_pos hLpos _) hroot
    _ = _ := by
      change (2 * sourceUniformConstant * threeHalvesPSeries ^ 4) *
          (N : ℝ) * L ^ 3 / L ^ (p + 4) =
        (2 * sourceUniformConstant * threeHalvesPSeries ^ 4) * (N : ℝ) / L ^ (p + 1)
      rw [hpow]
      field_simp [hLpos.ne'] <;> ring

theorem actualSource_squareTruncation_log_precision (s : Shell) (P : ℝ) :
    ∃ B0 : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ K : ℕ, 0 < K →
      |largeTail (actualSource s) K N -
        squareTruncatedTail (actualSource s) K N (commonTruncation B0 N)| ≤
          C * N / (Real.log N) ^ P := by
  let p : ℕ := Nat.ceil P
  let C : ℝ := 2 * sourceUniformConstant * threeHalvesPSeries ^ 4
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos (mul_pos (by norm_num) sourceUniformConstant_pos)
      (pow_pos threeHalvesPSeries_pos 4)
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨2 * (p + 4), C, hC, ?_⟩
  filter_upwards [hlog.eventually_ge_atTop 1] with N hL
  intro K hK
  have hLpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hL
  have hP : P ≤ ((p + 1 : ℕ) : ℝ) :=
    (Nat.le_ceil P).trans (by exact_mod_cast Nat.le_succ p)
  have hpow : (Real.log (N : ℝ)) ^ P ≤ (Real.log N) ^ (p + 1) := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hL hP
  exact (actualSource_squareTruncation_nat_precision s p K N hK hL).trans
    (div_le_div_of_nonneg_left (mul_nonneg hC.le (Nat.cast_nonneg N))
      (Real.rpow_pos_of_pos hLpos P) hpow)

end GoldbachChowla
