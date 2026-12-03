module
public import BCCK.LiteralPredictableHorizon
public import BCCK.RadialCap
public import BCCK.GivenGridPathBracket

/-! # Actual bounded finite-grid approximation on one original horizon

Clipped literal rectangle density and the fixed radial cap construct finite
selected grids on the same horizon. Every certificate stores actual left-past
measurability, a literal GivenGridIto field, its pointwise norm bound, strong
predictability, and genuine product L2 membership. Its classes converge in the
original product L2 space, with no stochastic identity or approximation premise.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.BoundedPredictableGrid
open LiteralPredictableDensity
open PAM.HilbertStepEnergy (timeMeasure)
variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsFiniteMeasure P]

abbrev left (r : Raw (E := E) ℱ) (i : r.support) : ℝ≥0 := i.1.left
abbrev right (r : Raw (E := E) ℱ) (i : r.support) : ℝ≥0 := i.1.right
abbrev event (r : Raw (E := E) ℱ) (i : r.support) : Set Ω := i.1.event
abbrev vector (r : Raw (E := E) ℱ) (i : r.support) : E := r i.1 • i.1.direction

def rawField (r : Raw (E := E) ℱ) (q : ℝ≥0 × Ω) : E :=
  FinitePredictableGrid.field (left ℱ r) (right ℱ r) (event ℱ r) (vector ℱ r) q.1 q.2

def field (R : ℝ≥0) (r : Raw (E := E) ℱ) (q : ℝ≥0 × Ω) : E :=
  RadialCap.cap R (rawField ℱ r q)

theorem stronglyPredictable_rawField (r : Raw (E := E) ℱ) :
    StronglyMeasurable[ℱ.predictable] (rawField ℱ r) := by
  classical
  unfold rawField FinitePredictableGrid.field
  apply Finset.stronglyMeasurable_fun_sum
  intro i _
  have hm := measurableSet_predictable_Ioc_prod i.1.left i.1.right i.1.measurable_event
  exact stronglyMeasurable_const.ite hm stronglyMeasurable_const

theorem stronglyPredictable_field (R : ℝ≥0) (r : Raw (E := E) ℱ) :
    StronglyMeasurable[ℱ.predictable] (field ℱ R r) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact RadialCap.stronglyMeasurable_cap R (stronglyPredictable_rawField ℱ r)

theorem memLp_rawField (r : Raw (E := E) ℱ) :
    MemLp (rawField ℱ r) 2 (timeMeasure.prod P) :=
  (Lp.memLp (evaluate ℱ P r)).ae_eq (evaluate_ae ℱ P r)

theorem memLp_field (R : ℝ≥0) (r : Raw (E := E) ℱ) :
    MemLp (field ℱ R r) 2 (timeMeasure.prod P) :=
  RadialCap.memLp_cap R (memLp_rawField ℱ P r)

theorem norm_field_le (R : ℝ≥0) (r : Raw (E := E) ℱ) (q : ℝ≥0 × Ω) :
    ‖field ℱ R r q‖ ≤ R := RadialCap.norm_cap_le_radius R _

theorem class_field (R : ℝ≥0) (r : Raw (E := E) ℱ) :
    (memLp_field ℱ P R r).toLp (field ℱ R r) = RadialCap.onLp R (evaluate ℱ P r) := by
  apply Lp.ext
  refine (memLp_field ℱ P R r).coeFn_toLp.trans ?_
  have hc : RadialCap.onLp R (evaluate ℱ P r) =ᵐ[timeMeasure.prod P]
      (fun q ↦ RadialCap.cap R (evaluate ℱ P r q)) :=
    (RadialCap.lipschitz_cap R).coeFn_compLp (RadialCap.cap_at_zero R) _
  exact ((evaluate_ae ℱ P r).fun_comp (RadialCap.cap R)).symm.trans hc.symm

theorem exists_grid (T R : ℝ≥0) (r : Raw (E := E) ℱ)
    (he : ∀ A ∈ r.support, A.left ≤ T ∧ A.right ≤ T) :
    ∃ (n : ℕ) (t : ℕ → ℝ≥0), Monotone t ∧ StrictMonoOn t (Iic n) ∧
      t 0 = 0 ∧ t n = T ∧
      (∀ k, Measurable[ℱ (t k)] (FinitePredictableGrid.selector
        (left ℱ r) (right ℱ r) (event ℱ r) t k)) ∧
      (∀ q, field ℱ R r q = GivenGridIto.field t
        (fun _ w ↦ RadialCap.cap R (FinitePredictableGrid.direction (vector ℱ r) w))
        (FinitePredictableGrid.selector (left ℱ r) (right ℱ r) (event ℱ r) t) n q) := by
  classical
  let S := r.support.image (fun A ↦ A.left) ∪ r.support.image (fun A ↦ A.right)
  have hS : ∀ s ∈ S, s ≤ T := by
    intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp h
      exact (he A hA).1
    · obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp h
      exact (he A hA).2
  obtain ⟨n,t,ht,hs,h0,hT,hmem⟩ := FinitePredictableGrid.exists_grid S T hS
  have ha (i : r.support) : ∃ k ≤ n, t k = left ℱ r i :=
    hmem _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i.1,i.2,rfl⟩))
  have hb (i : r.support) : ∃ k ≤ n, t k = right ℱ r i :=
    hmem _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i.1,i.2,rfl⟩))
  refine ⟨n,t,ht,hs,h0,hT,?_,?_⟩
  · intro k
    exact FinitePredictableGrid.measurable_selector _ _ _ t ℱ
      (fun i ↦ i.1.measurable_event) k
  · exact GivenGridPathBracket.transform_eq t ht _ _ _ _ n hs ha hb
      (RadialCap.cap R) (RadialCap.cap_at_zero R)

/-- Actual finite-grid data and all analytic witnesses on the unchanged product measure. -/
structure Certificate (T R : ℝ≥0) where
  sites : ℕ
  cells : ℕ
  time : ℕ → ℝ≥0
  monotone : Monotone time
  strict : StrictMonoOn time (Iic cells)
  start : time 0 = 0
  terminal : time cells = T
  direction : ℕ → Fin sites → E
  selector : ℕ → Ω → Fin sites
  measurable_selector : ∀ k, Measurable[ℱ (time k)] (selector k)
  bound : ∀ q, ‖GivenGridIto.field time direction selector cells q‖ ≤ R
  stronglyPredictable : StronglyMeasurable[ℱ.predictable]
    (GivenGridIto.field time direction selector cells)
  memLp : MemLp (GivenGridIto.field time direction selector cells) 2 (timeMeasure.prod P)

namespace Certificate
variable {ℱ P} {T R : ℝ≥0}
abbrev field (G : Certificate (E := E) ℱ P T R) : ℝ≥0 × Ω → E :=
  GivenGridIto.field G.time G.direction G.selector G.cells

def toLp (G : Certificate (E := E) ℱ P T R) : Lp E 2 (timeMeasure.prod P) :=
  G.memLp.toLp G.field
end Certificate

theorem exists_certificate (T R : ℝ≥0) (r : Raw (E := E) ℱ)
    (he : ∀ A ∈ r.support, A.left ≤ T ∧ A.right ≤ T) :
    ∃ G : Certificate (E := E) ℱ P T R,
      G.field = field ℱ R r ∧ G.toLp = RadialCap.onLp R (evaluate ℱ P r) := by
  classical
  obtain ⟨n,t,ht,hs,h0,hT,hL,hfield⟩ := exists_grid ℱ T R r he
  let J := r.support → Bool
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let U (k : ℕ) (j : Fin (Fintype.card J)) :=
    RadialCap.cap R (FinitePredictableGrid.direction (vector ℱ r) (e.symm j))
  let L (k : ℕ) (ω : Ω) := e (FinitePredictableGrid.selector
    (left ℱ r) (right ℱ r) (event ℱ r) t k ω)
  have hEq : GivenGridIto.field t U L n = field ℱ R r := by
    funext q
    rw [hfield q]
    simp only [GivenGridIto.field, U, L, Equiv.symm_apply_apply]
  let G : Certificate (E := E) ℱ P T R :=
    { sites := Fintype.card J
      cells := n
      time := t
      monotone := ht
      strict := hs
      start := h0
      terminal := hT
      direction := U
      selector := L
      measurable_selector := fun k ↦ (measurable_of_countable e).comp (hL k)
      bound := fun q ↦ by rw [hEq]; exact norm_field_le ℱ R r q
      stronglyPredictable := hEq.symm ▸ stronglyPredictable_field ℱ R r
      memLp := hEq.symm ▸ memLp_field ℱ P R r }
  refine ⟨G,hEq,?_⟩
  apply Eq.trans _ (class_field ℱ P R r)
  apply Lp.ext
  filter_upwards [G.memLp.coeFn_toLp, (memLp_field ℱ P R r).coeFn_toLp] with q hg hr
  exact hg.trans ((congrFun hEq q).trans hr.symm)

/-- The constructed bounded grids converge to the actual capped original class. -/
theorem exists_sequence (T R : ℝ≥0) (f : Lp E 2 (timeMeasure.prod P))
    (hf : AEStronglyMeasurable[ℱ.predictable] f (timeMeasure.prod P))
    (hz : ∀ᵐ q ∂timeMeasure.prod P, q.1 ∉ Ioc 0 T → f q = 0) :
    ∃ G : ℕ → Certificate (E := E) ℱ P T R,
      Tendsto (fun n ↦ (G n).toLp) atTop (𝓝 (RadialCap.onLp R f)) := by
  classical
  obtain ⟨r,he,hr⟩ := LiteralPredictableHorizon.exists_sequence_ambient ℱ P T f hf hz
  choose G hfield hclass using fun n ↦ exists_certificate ℱ P T R (r n) (he n)
  refine ⟨G,?_⟩
  simp_rw [hclass]
  exact ((RadialCap.lipschitz_cap R).continuous_compLp
    (RadialCap.cap_at_zero R)).continuousAt.tendsto.comp hr

omit [IsFiniteMeasure P] in
theorem onLp_eq_self (R : ℝ≥0) (f : Lp E 2 (timeMeasure.prod P))
    (hf : ∀ᵐ q ∂timeMeasure.prod P, ‖f q‖ ≤ R) : RadialCap.onLp R f = f := by
  apply Lp.ext
  filter_upwards [(RadialCap.lipschitz_cap R).coeFn_compLp (RadialCap.cap_at_zero R) f,
    hf] with q hq hb
  exact hq.trans (RadialCap.cap_eq_self R (f q) hb)

/-- A genuinely bounded original target is fixed by the cap, so these grids approximate it. -/
theorem exists_sequence_bounded (T R : ℝ≥0) (f : Lp E 2 (timeMeasure.prod P))
    (hf : AEStronglyMeasurable[ℱ.predictable] f (timeMeasure.prod P))
    (hz : ∀ᵐ q ∂timeMeasure.prod P, q.1 ∉ Ioc 0 T → f q = 0)
    (hb : ∀ᵐ q ∂timeMeasure.prod P, ‖f q‖ ≤ R) :
    ∃ G : ℕ → Certificate (E := E) ℱ P T R,
      Tendsto (fun n ↦ (G n).toLp) atTop (𝓝 f) := by
  simpa only [onLp_eq_self P R f hb] using exists_sequence ℱ P T R f hf hz

end BCCK.BoundedPredictableGrid
