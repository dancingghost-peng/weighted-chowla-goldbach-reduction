import GoldbachChowla.Analytic.GYConvolution

/-! Literal real-cutoff finite reindexing for Dirichlet convolution. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

theorem dirichlet_partial_convolution (f g : ArithmeticFunction ℝ) (w : ℕ → ℝ)
    {x : ℝ} (hx : 0 < x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (f*g) n*w n) =
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, f d*
        ∑ m ∈ Finset.Icc 1 ⌊x/(d : ℝ)⌋₊, g m*w (d*m) := by
  simp_rw [ArithmeticFunction.mul_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_sigma',Finset.sum_sigma']
  apply Finset.sum_nbij (fun a : Sigma (fun _ : ℕ => ℕ × ℕ) =>
    (⟨a.2.1,a.2.2⟩ : Sigma (fun _ : ℕ => ℕ)))
  · rintro ⟨n,d,m⟩ ha
    obtain ⟨hn,hdm⟩ := Finset.mem_sigma.mp ha
    have hn' := Finset.mem_Icc.mp hn
    have hdm' := Nat.mem_divisorsAntidiagonal.mp hdm
    have hd0 := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hdm
    have hm0 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hdm
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    have hdR : 0 < (d : ℝ) := by exact_mod_cast hdpos
    have hdle : d ≤ n := by nlinarith
    have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr hn'.2).trans (Nat.floor_le hx.le)
    have hreal : (d : ℝ)*(m : ℝ) = n := by exact_mod_cast hdm'.1
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨hdpos,hdle.trans hn'.2⟩,Finset.mem_Icc.mpr ⟨hmpos,?_⟩⟩
    apply Nat.le_floor
    apply (le_div_iff₀ hdR).mpr
    nlinarith
  · rintro ⟨n,d,m⟩ ha ⟨n',d',m'⟩ hb heq
    have hem : d = d' ∧ m = m' := by simpa using heq
    obtain ⟨rfl,rfl⟩ := hem
    have hn := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp ha).2).1
    have hn' := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hb).2).1
    dsimp at hn hn'
    have he : n = n' := by omega
    exact congrArg (fun t : ℕ => (⟨t,(d,m)⟩ : Sigma (fun _ : ℕ => ℕ × ℕ))) he
  · rintro ⟨d,m⟩ ha
    obtain ⟨hd,hm⟩ := Finset.mem_sigma.mp ha
    have hd' := Finset.mem_Icc.mp hd
    have hm' := Finset.mem_Icc.mp hm
    dsimp at hd' hm'
    have hdR : 0 < (d : ℝ) := by exact_mod_cast hd'.1
    have hmR : (m : ℝ) ≤ x/(d : ℝ) :=
      (Nat.cast_le.mpr hm'.2).trans (Nat.floor_le (by positivity : 0 ≤ x/(d : ℝ)))
    have hmulx : ((d*m : ℕ) : ℝ) ≤ x := by
      push_cast
      have hh := (le_div_iff₀ hdR).mp hmR
      nlinarith
    refine ⟨⟨d*m,(d,m)⟩,Finset.mem_sigma.mpr ⟨?_,?_⟩,rfl⟩
    · exact Finset.mem_Icc.mpr ⟨by nlinarith,Nat.le_floor hmulx⟩
    · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,mul_ne_zero (Nat.ne_of_gt hd'.1) (Nat.ne_of_gt hm'.1)⟩
  · rintro ⟨n,d,m⟩ ha
    have hn := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp ha).2).1
    dsimp at hn
    dsimp
    rw [← hn]
    ring

end GoldbachChowla
