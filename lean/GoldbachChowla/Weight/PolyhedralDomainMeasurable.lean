import GoldbachChowla.Weight.PolyhedralDomainCoagulation
import GoldbachChowla.Weight.IntegrableBounds

/-! Measurability of the actual manuscript weight and density integrand.
Filtering is handled by finite case splits on measurable scalar inequalities. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped BigOperators

namespace GoldbachChowla

attribute [local instance] Classical.propDecidable

private theorem measurable_list_forall {α ι : Type*} [MeasurableSpace α]
    (L : List ι) (P : ι → α → Prop) (hP : ∀ i ∈ L, Measurable (P i)) :
    Measurable (fun a => ∀ i ∈ L, P i a) := by
  induction L with
  | nil => simpa using (measurable_const : Measurable (fun _ : α => True))
  | cons i L ih =>
    simpa only [List.mem_cons, forall_eq_or_imp] using
      (hP i (by simp)).and (ih (fun j hj => hP j (by simp [hj])))

private theorem measurable_eval_sum {α : Type*} [MeasurableSpace α]
    (L : List (α → ℝ)) (hL : ∀ f ∈ L, Measurable f) :
    Measurable (fun a => (L.map (fun f => f a)).sum) := by
  induction L with
  | nil => simpa using (measurable_const : Measurable (fun _ : α => (0 : ℝ)))
  | cons f L ih =>
    simpa only [List.map_cons, List.sum_cons, Function.comp_def] using
      measurable_add.comp
        ((hL f (by simp)).prodMk (ih (fun g hg => hL g (by simp [hg]))))

private theorem measurable_eval_prod {α : Type*} [MeasurableSpace α]
    (L : List (α → ℝ)) (hL : ∀ f ∈ L, Measurable f) :
    Measurable (fun a => (L.map (fun f => f a)).prod) := by
  induction L with
  | nil => simpa using (measurable_const : Measurable (fun _ : α => (1 : ℝ)))
  | cons f L ih =>
    simpa only [List.map_cons, List.prod_cons, Function.comp_def] using
      measurable_mul.comp
        ((hL f (by simp)).prodMk (ih (fun g hg => hL g (by simp [hg]))))

private theorem measurableSet_weightZ_eval {α : Type*} [MeasurableSpace α]
    (L : List (α → ℝ)) (hL : ∀ f ∈ L, Measurable f) :
    MeasurableSet {a | WeightZ (L.map (fun f => f a))} := by
  let coordinates : α → Fin L.length → ℝ := fun a i => L[i.val] a
  have hc : Measurable coordinates :=
    Measurable.of_eval (fun i => hL _ (List.getElem_mem i.isLt))
  have h := (measurableSet_weightZ_coordinates L.length).preimage hc
  convert h using 1
  ext a
  change WeightZ (L.map (fun f => f a)) ↔ WeightZ (List.ofFn (coordinates a))
  rw [show List.ofFn (coordinates a) = L.map (fun f => f a) from
    List.ofFn_getElem_eq_map L (fun f => f a)]

private theorem measurableSet_coagulation_eval {α : Type*} [MeasurableSpace α]
    (L : List (α → ℝ)) (hL : ∀ f ∈ L, Measurable f) :
    MeasurableSet {a | CoagulationRegion (L.map (fun f => f a))} := by
  let coordinates : α → Fin L.length → ℝ := fun a i => L[i.val] a
  have hc : Measurable coordinates :=
    Measurable.of_eval (fun i => hL _ (List.getElem_mem i.isLt))
  have h := (measurableSet_coagulation_coordinates L.length).preimage hc
  convert h using 1
  ext a
  change CoagulationRegion (L.map (fun f => f a)) ↔
    CoagulationRegion (List.ofFn (coordinates a))
  rw [show List.ofFn (coordinates a) = L.map (fun f => f a) from
    List.ofFn_getElem_eq_map L (fun f => f a)]

private theorem measurable_rough_eval {α : Type*} [MeasurableSpace α]
    (L : List (α → ℝ)) (hL : ∀ f ∈ L, Measurable f) :
    Measurable (fun a => ∀ v ∈ L.map (fun f => f a), weightNu ≤ v) := by
  have h := measurable_list_forall L (fun f a => weightNu ≤ f a)
    (fun f hf => measurableSet_setOf.mp (measurableSet_le measurable_const (hL f hf)))
  convert h using 1
  ext a
  simp only [List.forall_mem_map]

theorem measurableSet_weightG1_eval {α : Type*} [MeasurableSpace α]
    (L : List (α → ℝ)) (hL : ∀ f ∈ L, Measurable f) :
    MeasurableSet {a | WeightG1 (L.map (fun f => f a))} := by
  have hlo : MeasurableSet {a | (L.map (fun f => f a)).sum < weightTheta} :=
    measurableSet_lt (measurable_eval_sum L hL) measurable_const
  exact (measurableSet_weightZ_eval L hL).inter ((measurable_rough_eval L hL).setOf.inter hlo)

theorem measurableSet_weightH_eval {α : Type*} [MeasurableSpace α]
    (L : List (α → ℝ)) (hL : ∀ f ∈ L, Measurable f) :
    MeasurableSet {a | WeightH (L.map (fun f => f a))} := by
  have hlen : Measurable (fun a : α => 2 ≤ (L.map (fun f => f a)).length) := by
    simpa only [List.length_map] using
      (measurable_const : Measurable (fun _ : α => 2 ≤ L.length))
  exact (measurableSet_coagulation_eval L hL).inter
    ((measurable_rough_eval L hL).setOf.inter hlen.setOf)

/-- A fixed scalar-list formula remains measurable after filtering on one
measurable scalar predicate. The induction enumerates all finite filter masks. -/
private theorem measurable_filtered_formula {α : Type*} [MeasurableSpace α]
    (F : List ℝ → ℝ)
    (hF : ∀ L : List (α → ℝ), (∀ f ∈ L, Measurable f) →
      Measurable (fun a => F (L.map (fun f => f a))))
    (p : ℝ → Prop) (hp : MeasurableSet {v | p v})
    (L : List (α → ℝ)) (hL : ∀ f ∈ L, Measurable f) :
    Measurable (fun a => F ((L.map (fun f => f a)).filter (fun v => decide (p v)))) := by
  classical
  have haux : ∀ L : List (α → ℝ), (∀ f ∈ L, Measurable f) →
      ∀ P : List (α → ℝ), (∀ f ∈ P, Measurable f) →
      Measurable (fun a => F (P.map (fun f => f a) ++
        (L.map (fun f => f a)).filter (fun v => decide (p v)))) := by
    intro L
    induction L with
    | nil =>
      intro _ P hP
      simpa using hF P hP
    | cons f L ih =>
      intro hL P hP
      have hf := hL f (by simp)
      have ht : ∀ g ∈ L, Measurable g := fun g hg => hL g (by simp [hg])
      have hPf : ∀ g ∈ P ++ [f], Measurable g := by
        intro g hg
        rcases List.mem_append.mp hg with hg | hg
        · exact hP g hg
        · have hgf := List.mem_singleton.mp hg
          subst g
          exact hf
      have htrue := ih ht (P ++ [f]) hPf
      have hfalse := ih ht P hP
      have hite : Measurable (fun a : α => if p (f a) then
          F ((P ++ [f]).map (fun g => g a) ++
            (L.map (fun g => g a)).filter (fun v => decide (p v)))
          else F (P.map (fun g => g a) ++
            (L.map (fun g => g a)).filter (fun v => decide (p v)))) :=
        Measurable.ite (hp.preimage hf) htrue hfalse
      convert hite using 1
      ext a
      by_cases ha : p (f a) <;>
        simp [ha, List.map_append, List.append_assoc]
  simpa using haux L hL [] (by simp)

private theorem measurable_weightBase_eval {α : Type*} [MeasurableSpace α]
    (L : List (α → ℝ)) (hL : ∀ f ∈ L, Measurable f) :
    Measurable (fun a => weightBase (L.map (fun f => f a))) := by
  have hquarter : MeasurableSet {a | ∀ v ∈ L.map (fun f => f a), v < (1 / 4 : ℝ)} := by
    have h := measurable_list_forall L (fun f a => f a < (1 / 4 : ℝ))
      (fun f hf => measurableSet_setOf.mp (measurableSet_lt (hL f hf) measurable_const))
    convert h.setOf using 1
    ext a
    simp only [List.forall_mem_map]
  unfold weightBase
  simp only [List.length_map]
  by_cases h0 : L.length = 0
  · simp only [if_pos h0]
    exact measurable_const
  · simp only [if_neg h0]
    by_cases h1 : L.length = 1
    · simp only [if_pos h1]
      exact measurable_const
    · simp only [if_neg h1]
      by_cases h2 : L.length = 2
      · simp only [if_pos h2]
        exact Measurable.ite hquarter measurable_const measurable_const
      · simp only [if_neg h2]
        exact measurable_const

theorem measurable_weightRaw_eval {α : Type*} [MeasurableSpace α]
    (L : List (α → ℝ)) (hL : ∀ f ∈ L, Measurable f) :
    Measurable (fun a => weightRaw (L.map (fun f => f a))) := by
  have hs : Measurable (fun a => (-1 : ℝ) ^
      ((L.map (fun f => f a)).filter (fun v => decide (v ≤ (1 / 8 : ℝ)))).length) := by
    apply measurable_filtered_formula (fun V => (-1 : ℝ) ^ V.length)
    · intro P _
      simpa only [List.length_map] using
        (measurable_const : Measurable (fun _ : α => (-1 : ℝ) ^ P.length))
    · exact measurableSet_le measurable_id measurable_const
    · exact hL
  have hl := measurable_filtered_formula weightBase
    (fun P hP => measurable_weightBase_eval P hP)
    (fun v : ℝ => (1 / 8 : ℝ) < v)
    (measurableSet_lt measurable_const measurable_id) L hL
  exact hs.mul hl

theorem measurable_explicitWeight_eval {α : Type*} [MeasurableSpace α]
    (L : List (α → ℝ)) (hL : ∀ f ∈ L, Measurable f) :
    Measurable (fun a => explicitWeight (L.map (fun f => f a))) :=
  Measurable.ite (measurableSet_weightG1_eval L hL)
    (measurable_weightRaw_eval L hL) measurable_const

theorem measurable_indexSubsetSum_eval {α : Type*} [MeasurableSpace α]
    (L : List (α → ℝ)) (hL : ∀ f ∈ L, Measurable f) :
    Measurable (fun a => indexSubsetSum (L.map (fun f => f a))) := by
  let terms : List (α → ℝ) := L.sublists.map
    (fun I a => explicitWeight (I.map (fun f => f a)))
  have hterms : ∀ f ∈ terms, Measurable f := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨I, hI, rfl⟩
    exact measurable_explicitWeight_eval I (fun g hg =>
      hL g ((List.mem_sublists.mp hI).subset hg))
  have hsum := measurable_eval_sum terms hterms
  simpa only [indexSubsetSum, List.sublists_map, List.map_map, Function.comp_def, terms]
    using hsum

private theorem measurable_pairwise_eval {α : Type*} [MeasurableSpace α]
    (L : List (α → ℝ)) (hL : ∀ f ∈ L, Measurable f) :
    Measurable (fun a => (L.map (fun f => f a)).Pairwise (· ≤ ·)) := by
  induction L with
  | nil => simpa using (measurable_const : Measurable (fun _ : α => True))
  | cons f L ih =>
    have hf := hL f (by simp)
    have ht : ∀ g ∈ L, Measurable g := fun g hg => hL g (by simp [hg])
    have hall := measurable_list_forall L (fun g a => f a ≤ g a)
      (fun g hg => measurableSet_setOf.mp (measurableSet_le hf (ht g hg)))
    convert hall.and (ih ht) using 1
    ext a
    simp only [List.map_cons, List.pairwise_cons, List.forall_mem_map]

def projectionFunctionList (r : ℕ) : List ((Fin r → ℝ) → ℝ) :=
  List.ofFn (fun i : Fin r => fun x => x i) ++ [fun x => 1 - ∑ i, x i]

theorem projectionFunctionList_eval (r : ℕ) (x : Fin r → ℝ) :
    (projectionFunctionList r).map (fun f => f x) = projectionVector r x := by
  simp only [projectionFunctionList, List.map_append, List.map_ofFn,
    List.map_cons, List.map_nil, projectionVector]
  rfl

theorem projectionFunctionList_measurable (r : ℕ) :
    ∀ f ∈ projectionFunctionList r, Measurable f := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · rcases List.mem_ofFn.mp hf with ⟨i, rfl⟩
    exact measurable_pi_apply i
  · simp only [List.mem_singleton] at hf
    subst f
    apply Measurable.const_sub
    exact (continuous_finset_sum _ (fun i _ => continuous_apply i)).measurable

theorem measurableSet_actualDensityDomain (r : ℕ) :
    MeasurableSet {x | actualDensityDomain r x} := by
  have hH := measurableSet_weightH_eval (projectionFunctionList r)
    (projectionFunctionList_measurable r)
  have hsorted := measurable_pairwise_eval (projectionFunctionList r)
    (projectionFunctionList_measurable r)
  simpa only [projectionFunctionList_eval, actualDensityDomain, Set.ofPred_and] using
    hH.inter hsorted.setOf

theorem measurable_actualLossIntegrand (r : ℕ) : Measurable (actualLossIntegrand r) := by
  classical
  have hnum := (measurable_indexSubsetSum_eval (projectionFunctionList r)
    (projectionFunctionList_measurable r)).neg
  have hden := measurable_eval_prod (projectionFunctionList r)
    (projectionFunctionList_measurable r)
  have hratio := hnum.div hden
  have h : Measurable (fun x => if actualDensityDomain r x then
      -indexSubsetSum ((projectionFunctionList r).map (fun f => f x)) /
        ((projectionFunctionList r).map (fun f => f x)).prod else (0 : ℝ)) :=
    Measurable.ite (measurableSet_actualDensityDomain r) hratio measurable_const
  unfold actualLossIntegrand
  simpa only [projectionFunctionList_eval] using h

theorem aestronglyMeasurable_actualLossIntegrand (r : ℕ) :
    AEStronglyMeasurable (actualLossIntegrand r) volume :=
  (measurable_actualLossIntegrand r).aestronglyMeasurable

theorem integrable_actualLossIntegrand (r : ℕ) : Integrable (actualLossIntegrand r) :=
  actualLossIntegrand_integrable_of_aestronglyMeasurable r
    (aestronglyMeasurable_actualLossIntegrand r)

theorem actual_density_integrable : DensityIntegrable := by
  intro r _
  exact integrable_actualLossIntegrand r

end GoldbachChowla
