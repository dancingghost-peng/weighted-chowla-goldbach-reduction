import GoldbachChowla.Analytic.WheelLocal
import GoldbachChowla.Analytic.ElementaryAsymptotics

/-! Uniform upper comparison of the actual finite wheel factor with the
actual singular series. Only Euler-product convergence is used here.
The estimate for the prime mass in the wheel is a separate analytic task. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Filter Topology

namespace GoldbachChowla

def oddWheelPrimes (a N : ℕ) : Finset ℕ :=
  (wheelPrimes a N).filter (fun p => 2 < p)

def oddEulerFactor (p : ℕ) : ℝ := 1 - 1 / (((p : ℝ)-1)^2)

def singularCorrection (p : ℕ) : ℝ := ((p : ℝ)-1) / ((p : ℝ)-2)

private theorem product_antitone_below_one {α : Type*} [DecidableEq α]
    (s t : Finset α) (f : α → ℝ) (hst : s ⊆ t)
    (h0 : ∀ i ∈ t, 0 ≤ f i) (h1 : ∀ i ∈ t, f i ≤ 1) :
    ∏ i ∈ t, f i ≤ ∏ i ∈ s, f i := by
  rw [← Finset.prod_sdiff hst]
  have htail : (∏ i ∈ t \ s, f i) ≤ 1 :=
    Finset.prod_le_one₀ (fun i hi => h0 i (Finset.mem_sdiff.mp hi).1)
      (fun i hi => h1 i (Finset.mem_sdiff.mp hi).1)
  simpa using mul_le_mul_of_nonneg_right htail
    (Finset.prod_nonneg (fun i hi => h0 i (hst hi)))

private theorem product_monotone_above_one {α : Type*} [DecidableEq α]
    (s t : Finset α) (f : α → ℝ) (hst : s ⊆ t)
    (h1 : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have htail : 1 ≤ ∏ i ∈ t \ s, f i := by
    calc
      (1 : ℝ) = ∏ _i ∈ t \ s, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
        (fun i hi => h1 i (Finset.mem_sdiff.mp hi).1)
  simpa using mul_le_mul_of_nonneg_right htail
    (Finset.prod_nonneg (fun i hi => zero_le_one.trans (h1 i (hst hi))))

theorem singularCorrection_ge_one (p : ℕ) (hp : 2 < p) :
    1 ≤ singularCorrection p := by
  have hpr : (2 : ℝ) < p := by exact_mod_cast hp
  unfold singularCorrection
  apply (le_div_iff₀ (show 0 < (p : ℝ)-2 by linarith)).mpr
  linarith

theorem wheelPrimeFactor_odd (N p : ℕ) (hp : 2 < p) :
    wheelPrimeFactor N p = oddEulerFactor p *
      (if p ∣ N then singularCorrection p else 1) := by
  have hpr : (2 : ℝ) < p := by exact_mod_cast hp
  have h1 : (p : ℝ)-1 ≠ 0 := by linarith
  have h2 : (p : ℝ)-2 ≠ 0 := by linarith
  unfold wheelPrimeFactor oddEulerFactor singularCorrection
  split_ifs
  · field_simp
    ring
  · ring

theorem wheelPrimes_eq_insert_odd (a N : ℕ)
    (hw : 2 ≤ ⌊wheelLimit a N⌋₊) :
    wheelPrimes a N = insert 2 (oddWheelPrimes a N) := by
  classical
  ext p
  simp only [oddWheelPrimes, wheelPrimes, Finset.mem_insert, Finset.mem_filter,
    Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hp⟩
    by_cases he : p = 2
    · exact Or.inl he
    · exact Or.inr ⟨⟨⟨hlo,hhi⟩, hp⟩, by omega⟩
  · rintro (rfl | ⟨hp, _⟩)
    · exact ⟨⟨le_rfl,hw⟩, Nat.prime_two⟩
    · exact hp

theorem wheelLocalFactor_eq_odd_product (a N : ℕ) (hN : Even N)
    (hw : 2 ≤ ⌊wheelLimit a N⌋₊) :
    wheelLocalFactor a N =
      2 * (∏ p ∈ oddWheelPrimes a N, oddEulerFactor p) *
      ∏ p ∈ (oddWheelPrimes a N).filter (fun p => p ∣ N),
        singularCorrection p := by
  classical
  rw [wheelLocalFactor_eq_prod, wheelPrimes_eq_insert_odd a N hw,
    Finset.prod_insert (by simp [oddWheelPrimes])]
  have htwo : wheelPrimeFactor N 2 = 2 := by
    norm_num [wheelPrimeFactor, hN.two_dvd]
  rw [htwo]
  have hprod : (∏ p ∈ oddWheelPrimes a N, wheelPrimeFactor N p) =
      (∏ p ∈ oddWheelPrimes a N, oddEulerFactor p) *
      ∏ p ∈ (oddWheelPrimes a N).filter (fun p => p ∣ N),
        singularCorrection p := by
    rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    exact wheelPrimeFactor_odd N p (Finset.mem_filter.mp hp).2
  rw [hprod]
  ring

theorem wheel_correction_le_full (a N : ℕ) (hN : 0 < N) :
    (∏ p ∈ (oddWheelPrimes a N).filter (fun p => p ∣ N),
      singularCorrection p) ≤
    ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), singularCorrection p := by
  classical
  apply product_monotone_above_one
  · intro p hp
    obtain ⟨hpw, hpd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpw, hp2⟩ := Finset.mem_filter.mp hpw
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_wheelPrimes a N p hpw, hpd, ne_of_gt hN⟩, hp2⟩
  · intro p hp
    exact singularCorrection_ge_one p (Finset.mem_filter.mp hp).2

theorem finite_odd_product_close (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset OddPrimeIndex,
      (∏ p ∈ s, primeEulerFactor p) ≤ (1+ε)*primeEulerProduct := by
  have hlt : primeEulerProduct < (1+ε)*primeEulerProduct := by
    nlinarith [primeEulerProduct_pos]
  have ht : Tendsto (fun s : Finset OddPrimeIndex => ∏ p ∈ s, primeEulerFactor p)
      atTop (𝓝 primeEulerProduct) := primeEulerFactor_multipliable.hasProd
  have he := ht.eventually (eventually_lt_nhds hlt)
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp he
  exact ⟨s, (hs s le_rfl).le⟩

theorem odd_wheel_product_le_finite (a N : ℕ) (s : Finset OddPrimeIndex)
    (hs : ∀ p ∈ s, p.val ∈ oddWheelPrimes a N) :
    (∏ p ∈ oddWheelPrimes a N, oddEulerFactor p) ≤
    ∏ p ∈ s, primeEulerFactor p := by
  classical
  have hsub : s.image (fun p : OddPrimeIndex => p.val) ⊆ oddWheelPrimes a N := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact hs q hq
  have hprod := product_antitone_below_one
    (s.image (fun p : OddPrimeIndex => p.val)) (oddWheelPrimes a N)
    oddEulerFactor hsub
    (fun p hp => (primeEulerFactor_pos
      ⟨p, prime_of_mem_wheelPrimes a N p (Finset.mem_filter.mp hp).1,
        (Finset.mem_filter.mp hp).2⟩).le)
    (fun p _ => by unfold oddEulerFactor; exact sub_le_self 1 (by positivity))
  rw [Finset.prod_image Subtype.coe_injective.injOn] at hprod
  exact hprod

theorem wheelLimit_tendsto (a : ℕ) (ha : 0 < a) :
    Tendsto (wheelLimit a) atTop atTop := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  unfold wheelLimit
  simpa only [Real.rpow_natCast, Function.comp_def] using
    (tendsto_rpow_atTop (show (0 : ℝ) < (a : ℝ) by exact_mod_cast ha)).comp hlog

theorem primeEulerProduct_le_finite (s : Finset OddPrimeIndex) :
    primeEulerProduct ≤ ∏ p ∈ s, primeEulerFactor p := by
  have ht : Tendsto (fun t : Finset OddPrimeIndex => ∏ p ∈ t, primeEulerFactor p)
      atTop (𝓝 primeEulerProduct) := primeEulerFactor_multipliable.hasProd
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop s] with t hst
  exact product_antitone_below_one s t primeEulerFactor hst
    (fun p _ => (primeEulerFactor_pos p).le)
    (fun p _ => sub_le_self 1 (primeEulerDefect_nonneg p))

theorem primeEulerProduct_le_odd_wheel_product (a N : ℕ) :
    primeEulerProduct ≤ ∏ p ∈ oddWheelPrimes a N, oddEulerFactor p := by
  classical
  let s : Finset OddPrimeIndex := (oddWheelPrimes a N).subtype
    (fun p => p.Prime ∧ 2 < p)
  have hs := primeEulerProduct_le_finite s
  change primeEulerProduct ≤ ∏ p ∈ (oddWheelPrimes a N).subtype
    (fun p => p.Prime ∧ 2 < p), oddEulerFactor p.val at hs
  rw [Finset.prod_subtype_of_mem oddEulerFactor] at hs
  · exact hs
  · intro p hp
    exact ⟨prime_of_mem_wheelPrimes a N p (Finset.mem_filter.mp hp).1,
      (Finset.mem_filter.mp hp).2⟩

theorem wheelLocalFactor_ge_base (a N : ℕ) (hN : Even N)
    (hw : 2 ≤ ⌊wheelLimit a N⌋₊) :
    2*primeEulerProduct ≤ wheelLocalFactor a N := by
  rw [wheelLocalFactor_eq_odd_product a N hN hw]
  have hc : 1 ≤ ∏ p ∈ (oddWheelPrimes a N).filter (fun p => p ∣ N),
      singularCorrection p := by
    calc
      (1 : ℝ) = ∏ _p ∈ (oddWheelPrimes a N).filter (fun p => p ∣ N), (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun p hp =>
        singularCorrection_ge_one p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
  have hp := primeEulerProduct_le_odd_wheel_product a N
  have hp0 : 0 ≤ 2 * ∏ p ∈ oddWheelPrimes a N, oddEulerFactor p :=
    mul_nonneg (by norm_num) (primeEulerProduct_pos.le.trans hp)
  calc
    _ ≤ 2 * ∏ p ∈ oddWheelPrimes a N, oddEulerFactor p :=
      mul_le_mul_of_nonneg_left hp (by norm_num)
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hc hp0

theorem eventuallyEven_wheelLocalFactor_le_singularSeries
    (a : ℕ) (ha : 0 < a) (ε : ℝ) (hε : 0 < ε) :
    EventuallyEven (fun N => wheelLocalFactor a N ≤ (1+ε)*singularSeries N) := by
  classical
  obtain ⟨s, hs⟩ := finite_odd_product_close ε hε
  let m : ℕ := max 2 (s.sup (fun p : OddPrimeIndex => p.val))
  have hlarge := (wheelLimit_tendsto a ha).eventually_ge_atTop (m : ℝ)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hlarge
  refine ⟨max 1 N₀, ?_⟩
  intro N hN he
  have hpos : 0 < N := by omega
  have hwm : m ≤ ⌊wheelLimit a N⌋₊ := Nat.le_floor (hN₀ N (by omega))
  have hw : 2 ≤ ⌊wheelLimit a N⌋₊ := (le_max_left _ _).trans hwm
  have hsub : ∀ p ∈ s, p.val ∈ oddWheelPrimes a N := by
    intro p hp
    have hp_le : p.val ≤ m := (Finset.le_sup hp).trans (le_max_right _ _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by have h := p.property.2; omega, hp_le.trans hwm⟩,
        p.property.1⟩, p.property.2⟩
  have hprod := (odd_wheel_product_le_finite a N s hsub).trans hs
  have hcorr := wheel_correction_le_full a N hpos
  rw [wheelLocalFactor_eq_odd_product a N he hw]
  have hcpos : 0 ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      singularCorrection p := Finset.prod_nonneg (fun p hp =>
        zero_le_one.trans (singularCorrection_ge_one p (Finset.mem_filter.mp hp).2))
  have hp0 : 0 ≤ ∏ p ∈ oddWheelPrimes a N, oddEulerFactor p :=
    Finset.prod_nonneg (fun p hp => (primeEulerFactor_pos
      ⟨p, prime_of_mem_wheelPrimes a N p (Finset.mem_filter.mp hp).1,
        (Finset.mem_filter.mp hp).2⟩).le)
  calc
    _ ≤ 2 * (∏ p ∈ oddWheelPrimes a N, oddEulerFactor p) *
        (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), singularCorrection p) :=
      mul_le_mul_of_nonneg_left hcorr (mul_nonneg (by norm_num) hp0)
    _ ≤ 2 * ((1+ε)*primeEulerProduct) *
        (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), singularCorrection p) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by norm_num)) hcpos
    _ = (1+ε)*singularSeries N := by
      change 2*((1+ε)*primeEulerProduct)*
        (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), singularCorrection p) =
        (1+ε)*(2*primeEulerProduct*
          (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), singularCorrection p))
      ring

end GoldbachChowla
