import GoldbachChowla.Analytic.MoebiusContour
import GoldbachChowla.Analytic.InverseZetaStrip

/-
Perron contour estimates for the actual Moebius sum. The Poisson-tail
argument follows the Apache-2.0 vendored MediumPNT.lean; the rectangle
has no pole and uses the proved reciprocal-zeta strip of this project.
-/
set_option autoImplicit false
noncomputable section
open Set Function Filter Complex Real MeasureTheory

namespace GoldbachChowla

theorem norm_perronPrefactor_le_one :
    ‖(1 : ℂ)/(2*(Real.pi : ℂ)*I)‖ ≤ 1 := by
  simp only [norm_div, norm_one, norm_mul, norm_I, mul_one,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  apply (div_le_one (by positivity : 0 < 2*Real.pi)).mpr
  linarith [Real.pi_gt_three]

theorem norm_perronPrefactor_mul_le (z : ℂ) :
    ‖((1 : ℂ)/(2*(Real.pi : ℂ)*I))*z‖ ≤ ‖z‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) norm_perronPrefactor_le_one

theorem poisson_kernel_integral_upper {σ T : ℝ} (hT : 3 < T) :
    ∫ t in Ici T, (‖(σ : ℂ)+t*I‖^2)⁻¹ ≤ T⁻¹ := by
  have he := integral_comp_neg_Iic (-T) (fun t : ℝ => (‖(σ : ℂ)+t*I‖^2)⁻¹)
  have hn : (fun t : ℝ => (‖(σ : ℂ)+(((-t : ℝ) : ℂ))*I‖^2)⁻¹) =
      (fun t : ℝ => (‖(σ : ℂ)+t*I‖^2)⁻¹) := by
    ext t
    simp only [← normSq_eq_norm_sq, normSq_add_mul_I, neg_sq]
  rw [neg_neg, hn, ← integral_Ici_eq_integral_Ioi] at he
  rw [← he]
  exact integral_evaluation σ T hT

theorem norm_perron_tail_lower {f : ℂ → ℂ} {σ T D : ℝ}
    (hσ : σ ≠ 0) (hT : 3 < T) (hD : 0 ≤ D)
    (hi : Integrable (fun t : ℝ => f (σ+t*I)))
    (hb : ∀ t : ℝ, ‖f (σ+t*I)‖ ≤ D*(‖(σ : ℂ)+t*I‖^2)⁻¹) :
    ‖((1 : ℂ)/(2*(Real.pi : ℂ)*I)) *
      (I * ∫ t in Iic (-T), f (σ+t*I))‖ ≤ D/T := by
  calc
    _ ≤ ‖I * ∫ t in Iic (-T), f (σ+t*I)‖ := norm_perronPrefactor_mul_le _
    _ = ‖∫ t in Iic (-T), f (σ+t*I)‖ := by simp
    _ ≤ ∫ t in Iic (-T), ‖f (σ+t*I)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Iic (-T), D*(‖(σ : ℂ)+t*I‖^2)⁻¹ := by
      exact integral_mono hi.restrict.norm ((poisson_kernel_integrable σ hσ).const_mul D).restrict hb
    _ = D*(∫ t in Iic (-T), (‖(σ : ℂ)+t*I‖^2)⁻¹) := integral_const_mul D _
    _ ≤ D*T⁻¹ := mul_le_mul_of_nonneg_left (integral_evaluation σ T hT) hD
    _ = D/T := by ring

theorem norm_perron_tail_upper {f : ℂ → ℂ} {σ T D : ℝ}
    (hσ : σ ≠ 0) (hT : 3 < T) (hD : 0 ≤ D)
    (hi : Integrable (fun t : ℝ => f (σ+t*I)))
    (hb : ∀ t : ℝ, ‖f (σ+t*I)‖ ≤ D*(‖(σ : ℂ)+t*I‖^2)⁻¹) :
    ‖((1 : ℂ)/(2*(Real.pi : ℂ)*I)) *
      (I * ∫ t in Ici T, f (σ+t*I))‖ ≤ D/T := by
  calc
    _ ≤ ‖I * ∫ t in Ici T, f (σ+t*I)‖ := norm_perronPrefactor_mul_le _
    _ = ‖∫ t in Ici T, f (σ+t*I)‖ := by simp
    _ ≤ ∫ t in Ici T, ‖f (σ+t*I)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ici T, D*(‖(σ : ℂ)+t*I‖^2)⁻¹ := by
      exact integral_mono hi.restrict.norm ((poisson_kernel_integrable σ hσ).const_mul D).restrict hb
    _ = D*(∫ t in Ici T, (‖(σ : ℂ)+t*I‖^2)⁻¹) := integral_const_mul D _
    _ ≤ D*T⁻¹ := mul_le_mul_of_nonneg_left (poisson_kernel_integral_upper hT) hD
    _ = D/T := by ring

theorem norm_moebiusSmoothedPerronIntegrand_le
    {ν : ℝ → ℝ} {ε X B Z : ℝ} {s : ℂ} (hX : 0 < X)
    (hz : ‖regularizedInverseZeta s‖ ≤ Z)
    (hm : ‖mellin (fun x => (Smooth1 ν ε x : ℂ)) s‖ ≤ B*(ε*‖s‖^2)⁻¹) :
    ‖moebiusSmoothedPerronIntegrand ν ε X s‖ ≤ Z*(B*(ε*‖s‖^2)⁻¹)*X^s.re := by
  unfold moebiusSmoothedPerronIntegrand
  exact norm_mul_le_of_le (norm_mul_le_of_le hz hm)
    (norm_cpow_eq_rpow_re_of_pos hX s).le

theorem moebiusSmoothedPerron_right_bound {ν : ℝ → ℝ}
    (hν : ContDiff ℝ 1 ν) (hsupp : support ν ⊆ Icc (1/2) 2) :
    ∃ B > 0, ∀ {ε X σ : ℝ}, 0 < ε → ε < 1 → 0 < X → 1 < σ → σ ≤ 2 →
      ∀ t : ℝ, ‖moebiusSmoothedPerronIntegrand ν ε X (σ+t*I)‖ ≤
        (B*‖riemannZeta (σ : ℂ)‖*X^σ/ε)*(‖(σ : ℂ)+t*I‖^2)⁻¹ := by
  obtain ⟨B,hB,hM⟩ := MellinOfSmooth1b hν hsupp
  refine ⟨B,hB,?_⟩
  intro ε X σ hε hε1 hX hσ hσ2 t
  have h := norm_moebiusSmoothedPerronIntegrand_le hX
    (norm_regularizedInverseZeta_le_zeta hσ t)
    (hM σ (by linarith) (σ+t*I) (by simp) (by simpa using hσ2) ε hε hε1)
  convert h using 1
  simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
  ring

theorem moebiusSmoothedPerron_horizontal_bound {ν : ℝ → ℝ}
    (hν : ContDiff ℝ 1 ν) (hsupp : support ν ⊆ Icc (1/2) 2) :
    ∃ B > 0, ∀ {ε X β σ T Z : ℝ}, 0 < ε → ε < 1 → 1 ≤ X →
      0 < β → β ≤ σ → σ ≤ 2 → 0 < T → 0 ≤ Z →
      (∀ s ∈ Icc β σ ×ℂ Icc (-T) T, ‖regularizedInverseZeta s‖ ≤ Z) →
      ∀ t ∈ ({-T,T} : Set ℝ),
        ‖HIntegral' (moebiusSmoothedPerronIntegrand ν ε X) β σ t‖ ≤
          2*B*Z*X^σ/(ε*T^2) := by
  obtain ⟨B,hB,hM⟩ := MellinOfSmooth1b hν hsupp
  refine ⟨B,hB,?_⟩
  intro ε X β σ T Z hε hε1 hX hβ hβσ hσ2 hT hZ hz t ht
  have htT : t^2 = T^2 := by rcases ht with ht|ht <;> simp_all
  have hint : ∀ u ∈ Set.uIoc β σ,
      ‖moebiusSmoothedPerronIntegrand ν ε X (u+t*I)‖ ≤ B*Z*X^σ/(ε*T^2) := by
    intro u hu
    rw [uIoc_of_le hβσ] at hu
    have hus : (u : ℂ)+t*I ∈ Icc β σ ×ℂ Icc (-T) T := by
      apply mem_reProdIm.mpr
      simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
        add_im, mul_I_im, zero_add]
      refine ⟨⟨hu.1.le,hu.2⟩,?_⟩
      rcases ht with ht|ht <;> simp_all <;> linarith
    have hnorm : T^2 ≤ ‖(u : ℂ)+t*I‖^2 := by
      rw [← normSq_eq_norm_sq, normSq_add_mul_I, htT]
      nlinarith [sq_nonneg u]
    have hden : 0 < ε*T^2 := by positivity
    have hm : ‖mellin (fun x => (Smooth1 ν ε x : ℂ)) (u+t*I)‖ ≤ B/(ε*T^2) := by
      apply (hM β hβ (u+t*I) (by simpa using hu.1.le)
        (by simpa using hu.2.trans hσ2) ε hε hε1).trans
      simp only [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hB.le hden (mul_le_mul_of_nonneg_left hnorm hε.le)
    have hb' : ‖moebiusSmoothedPerronIntegrand ν ε X (u+t*I)‖ ≤ Z*(B/(ε*T^2))*X^u := by
      unfold moebiusSmoothedPerronIntegrand
      exact norm_mul_le_of_le (norm_mul_le_of_le (hz _ hus) hm)
        (by simpa using (norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < X) ((u : ℂ)+t*I)).le)
    calc
      _ ≤ Z*(B/(ε*T^2))*X^u := hb'
      _ ≤ Z*(B/(ε*T^2))*X^σ := by gcongr; exact hu.2
      _ = _ := by ring
  calc
    _ ≤ ‖HIntegral (moebiusSmoothedPerronIntegrand ν ε X) β σ t‖ :=
      norm_perronPrefactor_mul_le _
    _ ≤ (B*Z*X^σ/(ε*T^2))*|σ-β| :=
      intervalIntegral.norm_integral_le_of_norm_le_const hint
    _ ≤ (B*Z*X^σ/(ε*T^2))*2 := by
      gcongr
      rw [abs_of_nonneg (sub_nonneg.mpr hβσ)]
      linarith
    _ = _ := by ring

theorem moebiusSmoothedPerron_left_bound {ν : ℝ → ℝ}
    (hν : ContDiff ℝ 1 ν) (hsupp : support ν ⊆ Icc (1/2) 2) :
    ∃ B > 0, ∀ {ε X β σ T Z : ℝ}, 0 < ε → ε < 1 → 0 < X →
      1/2 ≤ β → β ≤ σ → σ ≤ 2 → 0 ≤ T → 0 ≤ Z →
      (∀ s ∈ Icc β σ ×ℂ Icc (-T) T, ‖regularizedInverseZeta s‖ ≤ Z) →
        ‖((1 : ℂ)/(2*(Real.pi : ℂ)*I))*
          VIntegral (moebiusSmoothedPerronIntegrand ν ε X) β (-T) T‖ ≤
          8*B*Z*X^β*T/ε := by
  obtain ⟨B,hB,hM⟩ := MellinOfSmooth1b hν hsupp
  refine ⟨B,hB,?_⟩
  intro ε X β σ T Z hε hε1 hX hβ hβσ hσ2 hT hZ hz
  have hint : ∀ t ∈ Set.uIoc (-T) T,
      ‖moebiusSmoothedPerronIntegrand ν ε X (β+t*I)‖ ≤ 4*B*Z*X^β/ε := by
    intro t ht
    rw [uIoc_of_le (by linarith : -T ≤ T)] at ht
    have hs : (β : ℂ)+t*I ∈ Icc β σ ×ℂ Icc (-T) T := by
      apply mem_reProdIm.mpr
      simpa using (show β ∈ Icc β σ ∧ t ∈ Icc (-T) T from ⟨⟨le_rfl,hβσ⟩,⟨ht.1.le,ht.2⟩⟩)
    have hnorm : (1 : ℝ)/4 ≤ ‖(β : ℂ)+t*I‖^2 := by
      rw [← normSq_eq_norm_sq, normSq_add_mul_I]
      nlinarith [sq_nonneg t]
    have hm : ‖mellin (fun x => (Smooth1 ν ε x : ℂ)) (β+t*I)‖ ≤ 4*B/ε := by
      apply (hM β (by linarith) (β+t*I) (by simp)
        (by simpa using hβσ.trans hσ2) ε hε hε1).trans
      calc
        B*(ε*‖(β : ℂ)+t*I‖^2)⁻¹ ≤ B/(ε*(1/4)) := by
          rw [← div_eq_mul_inv]
          exact div_le_div_of_nonneg_left hB.le (by positivity)
            (mul_le_mul_of_nonneg_left hnorm hε.le)
        _ = _ := by ring
    calc
      _ ≤ Z*(4*B/ε)*X^β := by
        unfold moebiusSmoothedPerronIntegrand
        exact norm_mul_le_of_le (norm_mul_le_of_le (hz _ hs) hm)
          (by simpa using (norm_cpow_eq_rpow_re_of_pos hX ((β : ℂ)+t*I)).le)
      _ = _ := by ring
  calc
    _ ≤ ‖VIntegral (moebiusSmoothedPerronIntegrand ν ε X) β (-T) T‖ :=
      norm_perronPrefactor_mul_le _
    _ = ‖∫ t in -T..T, moebiusSmoothedPerronIntegrand ν ε X (β+t*I)‖ := by
      simp [VIntegral]
    _ ≤ (4*B*Z*X^β/ε)*|T-(-T)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const hint
    _ = _ := by rw [abs_of_nonneg (by linarith : 0 ≤ T-(-T))]; ring

end GoldbachChowla
