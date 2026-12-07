import GoldbachChowla.Reflection.YWindowFinite

/-! Exact finite marked-source algebra. The sums in this file retain every
legal second mark of one source integer. Distribution estimates and prices
are separate analytic inputs. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla.YWindow

/-- A second mark with relative coordinate `u` contributes the correction
`1 + z`, with `z = 1 - t - u`. -/
def markedCorrection (t u : ℝ) : ℝ := 2 - t - u

/-- Every eligible mark is retained before the source detector is added. -/
def markedTotal {ι : Type*} (s : Finset ι) (t : ℝ) (u : ι → ℝ) : ℝ :=
  ∑ i ∈ s, markedCorrection t (u i)

theorem markedTotal_eq {ι : Type*} (s : Finset ι) (t : ℝ) (u : ι → ℝ) :
    markedTotal s t u = (s.card : ℝ) * (2 - t) - ∑ i ∈ s, u i := by
  simp [markedTotal, markedCorrection, Finset.sum_sub_distrib, nsmul_eq_mul]
  ring

theorem four_marks_correction (t : ℝ) (u : Fin 4 → ℝ)
    (hsum : ∑ i, u i = 1 - t) :
    markedTotal Finset.univ t u = 7 - 3*t := by
  rw [markedTotal_eq, hsum]
  norm_num
  ring

/-- The four-mark expression uses the actual hard-detector value supplied
by its finite cutoff profile, once for the whole source integer. -/
theorem four_marks_net (t H : ℝ) (u : Fin 4 → ℝ)
    (hsum : ∑ i, u i = 1 - t) (hdet : H = -4 + 3*t) :
    -t + markedTotal Finset.univ t u + H = 3 - t := by
  rw [four_marks_correction t u hsum, hdet]
  ring

theorem three_marks_correction (t v : ℝ) (u : Fin 3 → ℝ)
    (hsum : ∑ i, u i = 1 - t - v) :
    markedTotal Finset.univ t u = 5 - 2*t + v := by
  rw [markedTotal_eq, hsum]
  norm_num
  ring

theorem three_marks_net (t v P halfP halfS gammaP gammaS : ℝ)
    (u : Fin 3 → ℝ) (hsum : ∑ i, u i = 1 - t - v) :
    -t + markedTotal Finset.univ t u +
      (-3 + 3*t + halfP - halfS + P - (t+v)*gammaP +
        (1-t-v)*gammaS) =
      2 + v + halfP - halfS + P - (t+v)*gammaP +
        (1-t-v)*gammaS := by
  rw [three_marks_correction t v u hsum]
  ring

/-- The two omitted logarithmic terms together remove one semiprime. -/
theorem semiprime_full_correction (b c : ℝ) (h : b + c ≠ 0) :
    c / (b+c) + b / (b+c) = 1 := by
  rw [← add_div]
  simpa [add_comm] using div_self h

/-- A source is charged once after adding every eligible correction. -/
theorem markedTotal_weighted {ι : Type*} (s : Finset ι) (t w : ℝ) (u : ι → ℝ) :
    w * markedTotal s t u = ∑ i ∈ s, w * markedCorrection t (u i) := by
  simp [markedTotal, Finset.mul_sum]

/-- The .505 lower bound on `t+u` prevents a fifth eligible second mark. -/
theorem eligible_mark_count_le_four {ι : Type*} (s : Finset ι) (t : ℝ)
    (u : ι → ℝ) (ht : t ≤ 380/1000)
    (hmark : ∀ i ∈ s, 505/1000-t ≤ u i)
    (hmass : ∑ i ∈ s, u i ≤ 1-t) : s.card ≤ 4 := by
  have hbound := Finset.sum_le_sum hmark
  simp only [Finset.sum_const, nsmul_eq_mul] at hbound
  by_contra! hcount
  have hcountN : 5 ≤ s.card := by omega
  have hcountR : (5 : ℝ) ≤ s.card := by exact_mod_cast hcountN
  have hpos : 0 ≤ 505/1000-t := by linarith
  have hprod := mul_le_mul_of_nonneg_right hcountR hpos
  nlinarith

/-- Each coordinate denotes a distinct prime, so a subset has its Moebius
sign. This list retains all subsets with their multiplicities. -/
def coordinateSubsets : List ℝ → List (ℝ × ℝ)
  | [] => [(0, 1)]
  | x :: xs => coordinateSubsets xs ++
      (coordinateSubsets xs).map (fun p => (x + p.1, -p.2))

/-- The normalized hard detector on a squarefree prime-coordinate list.
This finite object uses the two unsmoothed cutoffs of the local paper. -/
def hardCoordinateDetector (xs : List ℝ) : ℝ :=
  ((coordinateSubsets xs).map fun p =>
    p.2 * ((if p.1 < 1/2 then 1 else 0) -
      (if p.1 < 7/16 then p.1 else 0))).sum

set_option maxHeartbeats 3000000 in
theorem four_marks_hard_detector (t a b c d : ℝ)
    (htlo : 350/1000 ≤ t) (hthi : t ≤ 380/1000)
    (hsum : t+a+b+c+d = 1)
    (ha : 505/1000 ≤ t+a ∧ t+a ≤ 555/1000 ∧ a ≤ 193/1000)
    (hb : 505/1000 ≤ t+b ∧ t+b ≤ 555/1000 ∧ b ≤ 193/1000)
    (hc : 505/1000 ≤ t+c ∧ t+c ≤ 555/1000 ∧ c ≤ 193/1000)
    (hd : 505/1000 ≤ t+d ∧ t+d ≤ 555/1000 ∧ d ≤ 193/1000) :
    hardCoordinateDetector [t,a,b,c,d] = -4+3*t := by
  rcases ha with ⟨ha0,ha1,ha2⟩
  rcases hb with ⟨hb0,hb1,hb2⟩
  rcases hc with ⟨hc0,hc1,hc2⟩
  rcases hd with ⟨hd0,hd1,hd2⟩
  have hHalf0 : ((0 : ℝ)) < 1/2 := by linarith
  have hGamma0 : ((0 : ℝ)) < 7/16 := by linarith
  have hHalf1 : (t) < 1/2 := by linarith
  have hGamma1 : (t) < 7/16 := by linarith
  have hHalf2 : (a) < 1/2 := by linarith
  have hGamma2 : (a) < 7/16 := by linarith
  have hHalf3 : ¬ (t + (a)) < 1/2 := by linarith
  have hGamma3 : ¬ (t + (a)) < 7/16 := by linarith
  have hHalf4 : (b) < 1/2 := by linarith
  have hGamma4 : (b) < 7/16 := by linarith
  have hHalf5 : ¬ (t + (b)) < 1/2 := by linarith
  have hGamma5 : ¬ (t + (b)) < 7/16 := by linarith
  have hHalf6 : (a + (b)) < 1/2 := by linarith
  have hGamma6 : (a + (b)) < 7/16 := by linarith
  have hHalf7 : ¬ (t + (a + (b))) < 1/2 := by linarith
  have hGamma7 : ¬ (t + (a + (b))) < 7/16 := by linarith
  have hHalf8 : (c) < 1/2 := by linarith
  have hGamma8 : (c) < 7/16 := by linarith
  have hHalf9 : ¬ (t + (c)) < 1/2 := by linarith
  have hGamma9 : ¬ (t + (c)) < 7/16 := by linarith
  have hHalf10 : (a + (c)) < 1/2 := by linarith
  have hGamma10 : (a + (c)) < 7/16 := by linarith
  have hHalf11 : ¬ (t + (a + (c))) < 1/2 := by linarith
  have hGamma11 : ¬ (t + (a + (c))) < 7/16 := by linarith
  have hHalf12 : (b + (c)) < 1/2 := by linarith
  have hGamma12 : (b + (c)) < 7/16 := by linarith
  have hHalf13 : ¬ (t + (b + (c))) < 1/2 := by linarith
  have hGamma13 : ¬ (t + (b + (c))) < 7/16 := by linarith
  have hHalf14 : (a + (b + (c))) < 1/2 := by linarith
  have hGamma14 : ¬ (a + (b + (c))) < 7/16 := by linarith
  have hHalf15 : ¬ (t + (a + (b + (c)))) < 1/2 := by linarith
  have hGamma15 : ¬ (t + (a + (b + (c)))) < 7/16 := by linarith
  have hHalf16 : (d) < 1/2 := by linarith
  have hGamma16 : (d) < 7/16 := by linarith
  have hHalf17 : ¬ (t + (d)) < 1/2 := by linarith
  have hGamma17 : ¬ (t + (d)) < 7/16 := by linarith
  have hHalf18 : (a + (d)) < 1/2 := by linarith
  have hGamma18 : (a + (d)) < 7/16 := by linarith
  have hHalf19 : ¬ (t + (a + (d))) < 1/2 := by linarith
  have hGamma19 : ¬ (t + (a + (d))) < 7/16 := by linarith
  have hHalf20 : (b + (d)) < 1/2 := by linarith
  have hGamma20 : (b + (d)) < 7/16 := by linarith
  have hHalf21 : ¬ (t + (b + (d))) < 1/2 := by linarith
  have hGamma21 : ¬ (t + (b + (d))) < 7/16 := by linarith
  have hHalf22 : (a + (b + (d))) < 1/2 := by linarith
  have hGamma22 : ¬ (a + (b + (d))) < 7/16 := by linarith
  have hHalf23 : ¬ (t + (a + (b + (d)))) < 1/2 := by linarith
  have hGamma23 : ¬ (t + (a + (b + (d)))) < 7/16 := by linarith
  have hHalf24 : (c + (d)) < 1/2 := by linarith
  have hGamma24 : (c + (d)) < 7/16 := by linarith
  have hHalf25 : ¬ (t + (c + (d))) < 1/2 := by linarith
  have hGamma25 : ¬ (t + (c + (d))) < 7/16 := by linarith
  have hHalf26 : (a + (c + (d))) < 1/2 := by linarith
  have hGamma26 : ¬ (a + (c + (d))) < 7/16 := by linarith
  have hHalf27 : ¬ (t + (a + (c + (d)))) < 1/2 := by linarith
  have hGamma27 : ¬ (t + (a + (c + (d)))) < 7/16 := by linarith
  have hHalf28 : (b + (c + (d))) < 1/2 := by linarith
  have hGamma28 : ¬ (b + (c + (d))) < 7/16 := by linarith
  have hHalf29 : ¬ (t + (b + (c + (d)))) < 1/2 := by linarith
  have hGamma29 : ¬ (t + (b + (c + (d)))) < 7/16 := by linarith
  have hHalf30 : ¬ (a + (b + (c + (d)))) < 1/2 := by linarith
  have hGamma30 : ¬ (a + (b + (c + (d)))) < 7/16 := by linarith
  have hHalf31 : ¬ (t + (a + (b + (c + (d))))) < 1/2 := by linarith
  have hGamma31 : ¬ (t + (a + (b + (c + (d))))) < 7/16 := by linarith
  simp only [hardCoordinateDetector, coordinateSubsets, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.nil_append, List.cons_append, neg_neg, add_zero]
  simp only [hHalf0, hGamma0, hHalf1, hGamma1, hHalf2, hGamma2, hHalf3, hGamma3, hHalf4, hGamma4, hHalf5, hGamma5, hHalf6, hGamma6, hHalf7, hGamma7, hHalf8, hGamma8, hHalf9, hGamma9, hHalf10, hGamma10, hHalf11, hGamma11, hHalf12, hGamma12, hHalf13, hGamma13, hHalf14, hGamma14, hHalf15, hGamma15, hHalf16, hGamma16, hHalf17, hGamma17, hHalf18, hGamma18, hHalf19, hGamma19, hHalf20, hGamma20, hHalf21, hGamma21, hHalf22, hGamma22, hHalf23, hGamma23, hHalf24, hGamma24, hHalf25, hGamma25, hHalf26, hGamma26, hHalf27, hGamma27, hHalf28, hGamma28, hHalf29, hGamma29, hHalf30, hGamma30, hHalf31, hGamma31, ↓reduceIte]
  linarith

/-- Away from the cutoff faces, an unmarked coordinate in the compact
five-prime band contributes one of these three exact values. -/
def compactUnmarked (p : ℝ) : ℝ :=
  if p < 1/2 then 1 else if p < 9/16 then -1 else -p

theorem compactUnmarked_upper {p : ℝ} (hp : 1/2 ≤ p) :
    compactUnmarked p ≤ -1/2 := by
  unfold compactUnmarked
  rw [ite_eq_right (not_lt.mpr hp)]
  split <;> linarith

theorem compact_zero_marks_no_low {t p0 p1 p2 p3 : ℝ}
    (ht : t ≤ 380/1000)
    (h0 : 1/2 ≤ p0) (h1 : 1/2 ≤ p1) (h2 : 1/2 ≤ p2) (h3 : 1/2 ≤ p3) :
    2*t + compactUnmarked p0 + compactUnmarked p1 +
      compactUnmarked p2 + compactUnmarked p3 ≤ 0 := by
  linarith [compactUnmarked_upper h0, compactUnmarked_upper h1,
    compactUnmarked_upper h2, compactUnmarked_upper h3]

theorem compact_one_mark_no_low {t z p1 p2 p3 : ℝ}
    (ht : t ≤ 380/1000) (hz : z ≤ 495/1000)
    (h1 : 1/2 ≤ p1) (h2 : 1/2 ≤ p2) (h3 : 1/2 ≤ p3) :
    2*t + z + compactUnmarked p1 + compactUnmarked p2 + compactUnmarked p3 ≤ 0 := by
  linarith [compactUnmarked_upper h1, compactUnmarked_upper h2,
    compactUnmarked_upper h3]

theorem compact_zero_marks_one_low {t p0 p1 p2 p3 : ℝ}
    (ht : t ≤ 380/1000) (h0lo : 475/1000 ≤ p0) (h0hi : p0 < 1/2)
    (h1 : 1/2 ≤ p1) (h2 : 1/2 ≤ p2) (h3 : 1/2 ≤ p3)
    (hsum : p0+p1+p2+p3 = 1+3*t) :
    2*t + compactUnmarked p0 + compactUnmarked p1 +
      compactUnmarked p2 + compactUnmarked p3 ≤ 0 := by
  have hsmall : p1 < 9/16 ∨ p2 < 9/16 ∨ p3 < 9/16 := by
    by_contra! h
    linarith
  have heq : compactUnmarked p0 = 1 := by
    unfold compactUnmarked
    rw [ite_eq_left h0hi]
  rw [heq]
  rcases hsmall with h | h | h
  · have hh : compactUnmarked p1 = -1 := by
      unfold compactUnmarked
      rw [ite_eq_right (not_lt.mpr h1), ite_eq_left h]
    rw [hh]
    linarith [compactUnmarked_upper h2, compactUnmarked_upper h3]
  · have hh : compactUnmarked p2 = -1 := by
      unfold compactUnmarked
      rw [ite_eq_right (not_lt.mpr h2), ite_eq_left h]
    rw [hh]
    linarith [compactUnmarked_upper h1, compactUnmarked_upper h3]
  · have hh : compactUnmarked p3 = -1 := by
      unfold compactUnmarked
      rw [ite_eq_right (not_lt.mpr h3), ite_eq_left h]
    rw [hh]
    linarith [compactUnmarked_upper h1, compactUnmarked_upper h2]

end GoldbachChowla.YWindow
