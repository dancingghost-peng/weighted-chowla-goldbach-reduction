import GoldbachChowla.Analytic.PrimeCharacterMasks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Prime-character interval estimates at the actual axis scale.
The ambient target only sets the logarithmic conductor range and the two
unit masks. The cancellation bound is proportional to the actual prefix
scale `U`, uniformly once `U >= N^sigma`. -/
set_option autoImplicit false
noncomputable section
open Filter Asymptotics
open scoped BigOperators Classical

namespace GoldbachChowla

theorem primeCharacterOn_Ioc_eq_sub (a b : ℕ) (hab : a ≤ b)
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    primeCharacterOn (Finset.Ioc a b) χ =
      primeCharacterPrefix b χ - primeCharacterPrefix a χ := by
  have hset : (Finset.range (b+1)).filter Nat.Prime =
      (Finset.range (a+1)).filter Nat.Prime ∪ (Finset.Ioc a b).filter Nat.Prime := by
    ext p
    by_cases hp : p.Prime <;>
      simp [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc, hp] <;> omega
  have hdisj : Disjoint ((Finset.range (a+1)).filter Nat.Prime)
      ((Finset.Ioc a b).filter Nat.Prime) := by
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    have ha := (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
    have hb := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp').1).1
    omega
  unfold primeCharacterOn primeCharacterPrefix
  rw [hset, Finset.sum_union hdisj]
  ring

theorem primeCharacterSmallModuli_interval_precision (D H : ℝ) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ U : ℕ in atTop, ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ (Real.log U)^D → ∀ a b : ℕ, a ≤ b → b ≤ U →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖primeCharacterOn (Finset.Ioc a b) χ‖ ≤ C*U/(Real.log U)^H := by
  obtain ⟨C,hC,hprefix⟩ := primeCharacterSmallModuli_prefix_precision D H hH
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hprefix] with U hU
  intro q hq hqlog a b hab hb χ hχ
  rw [primeCharacterOn_Ioc_eq_sub a b hab χ]
  calc
    _ ≤ ‖primeCharacterPrefix b χ‖ + ‖primeCharacterPrefix a χ‖ := norm_sub_le _ _
    _ ≤ C*U/(Real.log U)^H + C*U/(Real.log U)^H :=
      add_le_add (hU q hq hqlog b hb χ hχ) (hU q hq hqlog a (hab.trans hb) χ hχ)
    _ = _ := by ring

theorem primeCharacter_power_interval_precision (sigma D H : ℝ)
    (hsigma : 0 < sigma) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ U q : ℕ,
      (N : ℝ)^sigma ≤ (U : ℝ) → 0 < q → (q : ℝ) ≤ (Real.log N)^D →
      ∀ a b : ℕ, a ≤ b → b ≤ U → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖primeCharacterOn (Finset.Ioc a b) χ‖ ≤ C*U/(Real.log N)^H := by
  let M := max D 0
  have hM : 0 ≤ M := le_max_right D 0
  obtain ⟨C,hC,hinterval⟩ := primeCharacterSmallModuli_interval_precision (M+1) H hH
  obtain ⟨U0,hU0⟩ := Filter.eventually_atTop.mp hinterval
  have hpower : Tendsto (fun N : ℕ => (N : ℝ)^sigma) atTop atTop :=
    (_root_.tendsto_rpow_atTop hsigma).comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsigmap : 0 < sigma^(M+1) := Real.rpow_pos_of_pos hsigma _
  refine ⟨C/sigma^H,by positivity,?_⟩
  filter_upwards [hpower.eventually_ge_atTop (U0 : ℝ), hlog.eventually_ge_atTop 1,
    hlog.eventually_ge_atTop (1/(sigma^(M+1))), eventually_ge_atTop (1 : ℕ)]
      with N hlarge hL hlargeL hN
  intro U q hNU hq hqlog a b hab hb χ hχ
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hLp : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hL
  have hUpos : (0 : ℝ) < U := (Real.rpow_pos_of_pos hNr sigma).trans_le hNU
  have hU0' : U0 ≤ U := by exact_mod_cast hlarge.trans hNU
  have hlogs : sigma*Real.log (N : ℝ) ≤ Real.log (U : ℝ) := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hNr sigma) hNU
    rwa [Real.log_rpow hNr] at hh
  have hLogU : 0 < Real.log (U : ℝ) := (mul_pos hsigma hLp).trans_le hlogs
  have hunit : 1 ≤ sigma^(M+1)*Real.log (N : ℝ) := by
    have hh := (div_le_iff₀ hsigmap).mp hlargeL
    simpa only [mul_comm] using hh
  have hmodulus : (q : ℝ) ≤ (Real.log U)^(M+1) := by
    calc
      _ ≤ (Real.log N)^D := hqlog
      _ ≤ (Real.log N)^M := Real.rpow_le_rpow_of_exponent_le hL (le_max_left D 0)
      _ = (Real.log N)^M*1 := by ring
      _ ≤ (Real.log N)^M*(sigma^(M+1)*Real.log N) :=
        mul_le_mul_of_nonneg_left hunit (Real.rpow_nonneg hLp.le _)
      _ = (sigma*Real.log N)^(M+1) := by
        rw [Real.mul_rpow hsigma.le hLp.le, Real.rpow_add hLp, Real.rpow_one]
        ring
      _ ≤ (Real.log U)^(M+1) := Real.rpow_le_rpow (by positivity) hlogs (by linarith)
  have hden : sigma^H*(Real.log N)^H ≤ (Real.log U)^H := by
    rw [← Real.mul_rpow hsigma.le hLp.le]
    exact Real.rpow_le_rpow (by positivity) hlogs hH.le
  refine (hU0 U hU0' q hq hmodulus a b hab hb χ hχ).trans ?_
  calc
    C*U/(Real.log U)^H ≤ C*U/(sigma^H*(Real.log N)^H) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = (C/sigma^H)*U/(Real.log N)^H := by ring

theorem primeCharacter_masked_power_interval_precision (sigma D H : ℝ)
    (hsigma : 0 < sigma) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ U q e : ℕ,
      (N : ℝ)^sigma ≤ (U : ℝ) → 0 < q → (q : ℝ) ≤ (Real.log N)^D →
      0 < e → e ≤ N → ∀ a b : ℕ, a ≤ b → b ≤ U →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖primeCharacterMaskedOn N e (Finset.Ioc a b) χ‖ ≤ C*U/(Real.log N)^H := by
  obtain ⟨C,hC,hinterval⟩ := primeCharacter_power_interval_precision sigma D H hsigma hH
  have hlo : (fun X : ℝ => (Real.log X)^(H+1)) =o[atTop]
      (fun X : ℝ => X^sigma) := isLittleO_log_rpow_rpow_atTop (H+1) hsigma
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogtwo : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨C+2/Real.log 2,by positivity,?_⟩
  filter_upwards [hinterval,tendsto_natCast_atTop_atTop.eventually hlo.eventuallyLE,
    hlog.eventually_ge_atTop 1,eventually_ge_atTop (1 : ℕ)] with N hi hp hL hN
  intro U q e hNU hq hqlog he heN a b hab hb χ hχ
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hLp : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hL
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hLp.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hNr.le _)] at hp
  have hloge : Real.log (e : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by exact_mod_cast he) (by exact_mod_cast heN)
  have hscale : Real.log (N : ℝ) ≤ (U : ℝ)/(Real.log N)^H := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hLp H)).mpr
    calc
      Real.log (N : ℝ)*(Real.log N)^H = (Real.log N)^(H+1) := by
        rw [Real.rpow_add hLp, Real.rpow_one]
        ring
      _ ≤ (N : ℝ)^sigma := hp
      _ ≤ (U : ℝ) := hNU
  have hmask : (Real.log N+Real.log e)/Real.log 2 ≤
      (2/Real.log 2)*((U : ℝ)/(Real.log N)^H) := by
    calc
      _ ≤ (2*Real.log N)/Real.log 2 :=
        div_le_div_of_nonneg_right (by linarith) hlogtwo.le
      _ = (2/Real.log 2)*Real.log N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)
  calc
    _ ≤ ‖primeCharacterOn (Finset.Ioc a b) χ‖+(Real.log N+Real.log e)/Real.log 2 :=
      primeCharacterMaskedOn_norm_le N e (by omega) (by omega) (Finset.Ioc a b) χ
    _ ≤ C*U/(Real.log N)^H+(2/Real.log 2)*((U : ℝ)/(Real.log N)^H) :=
      add_le_add (hi U q hNU hq hqlog a b hab hb χ hχ) hmask
    _ = _ := by ring

end GoldbachChowla
