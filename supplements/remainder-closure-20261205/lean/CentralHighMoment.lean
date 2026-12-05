import TypeIIDefects.HighProductKernel
import TypeIIHeightSharp
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
namespace GoldbachChowla.TypeIIDefects

def centralHighEntry (s : Shell) (N p V R d v : ℕ) : ℝ :=
  muR d * highProductRawTypeIIEntry s N p V R d v

def centralHighRow (s : Shell) (N p V R v : ℕ) (ds : Finset ℕ) : ℝ :=
  ∑ d ∈ ds, centralHighEntry s N p V R d v

def centralHighNumerator (s : Shell) (N V R : ℕ) (ps ds vs : Finset ℕ) : ℝ :=
  ∑ p ∈ ps, Real.log (p : ℝ) * ∑ v ∈ vs, centralHighRow s N p V R v ds

def centralHighWeight (ps vs : Finset ℕ) : ℝ :=
  (vs.card : ℝ) * ∑ p ∈ ps, Real.log (p : ℝ)

def centralHighMoment (s : Shell) (N V R : ℕ) (ps ds vs : Finset ℕ) : ℝ :=
  ∑ p ∈ ps, Real.log (p : ℝ) * ∑ v ∈ vs, (centralHighRow s N p V R v ds)^2

def centralHighDiagonal (s : Shell) (N V R : ℕ) (ps ds vs : Finset ℕ) : ℝ :=
  ∑ p ∈ ps, Real.log (p : ℝ) * ∑ v ∈ vs,
    ∑ d ∈ ds, (centralHighEntry s N p V R d v)^2

def centralHighOffDiagonal (s : Shell) (N V R : ℕ) (ps ds vs : Finset ℕ) : ℝ :=
  ∑ p ∈ ps, Real.log (p : ℝ) * ∑ v ∈ vs,
    ∑ d ∈ ds, ∑ e ∈ ds.erase d,
      centralHighEntry s N p V R d v * centralHighEntry s N p V R e v

theorem centralHighBox_eq_numerator (s : Shell) (N V R : ℕ) (ps ds vs : Finset ℕ) :
    highProductSignedTypeIIBox s N V R ps ds vs =
      centralHighNumerator s N V R ps ds vs / Real.log N := by
  unfold highProductSignedTypeIIBox centralHighNumerator
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  congr 1
  unfold highProductSignedTypeIIInner TypeIIBox centralHighRow centralHighEntry
  simp only [Finset.product_eq_sprod]
  rw [Finset.sum_product]
  exact Finset.sum_comm

theorem centralHighRow_sq_expand (s : Shell) (N p V R v : ℕ) (ds : Finset ℕ) :
    (centralHighRow s N p V R v ds)^2 =
      (∑ d ∈ ds, (centralHighEntry s N p V R d v)^2) +
        ∑ d ∈ ds, ∑ e ∈ ds.erase d,
          centralHighEntry s N p V R d v * centralHighEntry s N p V R e v := by
  unfold centralHighRow
  rw [pow_two,Finset.sum_mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  simpa [pow_two] using (Finset.add_sum_erase ds
    (fun e => centralHighEntry s N p V R d v * centralHighEntry s N p V R e v) hd).symm

theorem centralHighMoment_eq_diagonal_add_off (s : Shell) (N V R : ℕ)
    (ps ds vs : Finset ℕ) :
    centralHighMoment s N V R ps ds vs =
      centralHighDiagonal s N V R ps ds vs + centralHighOffDiagonal s N V R ps ds vs := by
  unfold centralHighMoment centralHighDiagonal centralHighOffDiagonal
  simp_rw [centralHighRow_sq_expand,Finset.sum_add_distrib,mul_add,Finset.sum_add_distrib]

theorem centralHighNumerator_cauchy (s : Shell) (N V R : ℕ) (ps ds vs : Finset ℕ) :
    (centralHighNumerator s N V R ps ds vs)^2 ≤
      centralHighWeight ps vs * centralHighMoment s N V R ps ds vs := by
  let rows := ps.product vs
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul rows
    (r := fun z => Real.log (z.1 : ℝ) * centralHighRow s N z.1 V R z.2 ds)
    (f := fun z => Real.log (z.1 : ℝ))
    (g := fun z => Real.log (z.1 : ℝ) * (centralHighRow s N z.1 V R z.2 ds)^2)
    (fun z hz => Real.log_natCast_nonneg z.1)
    (fun z hz => mul_nonneg (Real.log_natCast_nonneg z.1) (sq_nonneg _))
    (fun z hz => le_of_eq (by ring))
  simpa [rows,Finset.sum_product,← Finset.mul_sum,centralHighNumerator,
    centralHighWeight,centralHighMoment,mul_assoc,mul_comm,mul_left_comm] using h

theorem centralHighEntry_abs_le (s : Shell) (N p V R d v : ℕ)
    (hprod : 1 < d*v) (hle : v ≤ d*v) :
    |centralHighEntry s N p V R d v| ≤ Real.log N * sharpSourceHeight := by
  unfold centralHighEntry
  rw [abs_mul]
  calc
    _ ≤ 1 * |rawTypeIIEntry s N p V d v| :=
      mul_le_mul (muR_abs_le_one d)
        (highProductRawTypeIIEntry_abs_le_raw s N p V R d v) (abs_nonneg _) (by norm_num)
    _ = _ := one_mul _
    _ ≤ _ := rawTypeIIEntry_abs_le_uniform_sharp s N p V d v hprod hle

theorem centralHighDiagonal_le (s : Shell) (N V R : ℕ) (ps ds vs : Finset ℕ)
    (hprod : ∀ d ∈ ds, ∀ v ∈ vs, 1 < d*v ∧ v ≤ d*v) :
    centralHighDiagonal s N V R ps ds vs ≤
      (Real.log N * sharpSourceHeight)^2 * ds.card * vs.card *
        (∑ p ∈ ps, Real.log (p : ℝ)) := by
  have hterm : ∀ p : ℕ, ∀ d ∈ ds, ∀ v ∈ vs,
      (centralHighEntry s N p V R d v)^2 ≤ (Real.log N * sharpSourceHeight)^2 := by
    intro p d hd v hv
    obtain ⟨h1,h2⟩ := hprod d hd v hv
    have hb := centralHighEntry_abs_le s N p V R d v h1 h2
    have hh := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.log_natCast_nonneg N)
      sharpSourceHeight_nonneg)).mpr hb
    simpa only [sq_abs] using hh
  unfold centralHighDiagonal
  calc
    _ ≤ ∑ p ∈ ps, Real.log (p : ℝ) * ∑ v ∈ vs, ∑ d ∈ ds,
        (Real.log N * sharpSourceHeight)^2 := by
      apply Finset.sum_le_sum
      intro p hp
      apply mul_le_mul_of_nonneg_left _ (Real.log_natCast_nonneg p)
      apply Finset.sum_le_sum
      intro v hv
      exact Finset.sum_le_sum (fun d hd => hterm p d hd v hv)
    _ = _ := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      rw [← Finset.sum_mul]
      ring

#print axioms centralHighBox_eq_numerator
#print axioms centralHighMoment_eq_diagonal_add_off
#print axioms centralHighNumerator_cauchy
#print axioms centralHighDiagonal_le
end GoldbachChowla.TypeIIDefects
