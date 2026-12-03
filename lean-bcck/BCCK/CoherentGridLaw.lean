module
public import BCCK.VaryingGridLaw
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! # A single probability law for compatible adjacent grid refinements -/

@[expose] public section
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 700000

namespace BCCK.CoherentGridLaw

variable {Y : Type*} [MeasurableSpace Y]

/-- The joint law of a fine sample and its deterministic restriction. -/
def graphLaw (r : Y → Y) (m : Measure Y) : Measure (Y × Y) :=
  m.map (fun y ↦ (r y,y))

theorem graphLaw_probability (r : Y → Y) {m : Measure Y} [IsProbabilityMeasure m]
    (hr : Measurable r) : IsProbabilityMeasure (graphLaw r m) :=
  (Measure.isProbabilityMeasure_map_iff
    (show AEMeasurable (fun y ↦ (r y,y)) m from (hr.prodMk measurable_id).aemeasurable)).2
    inferInstance

theorem graphLaw_fst (r : Y → Y) (hr : Measurable r) (m : Measure Y) :
    (graphLaw r m).fst = m.map r := by
  have h : Measurable (fun y ↦ (r y,y)) := hr.prodMk measurable_id
  unfold graphLaw Measure.fst
  rw [Measure.map_map measurable_fst h]
  rfl

theorem graphLaw_snd (r : Y → Y) (hr : Measurable r) (m : Measure Y) :
    (graphLaw r m).snd = m := by
  have h : Measurable (fun y ↦ (r y,y)) := hr.prodMk measurable_id
  unfold graphLaw Measure.snd
  rw [Measure.map_map measurable_snd h]
  exact Measure.map_id

variable [StandardBorelSpace Y] [Nonempty Y]

/-- Refine a level by conditioning the fine grid on its restriction. -/
def refineKernel (r : Y → Y) (hr : Measurable r) (m : Measure Y)
    [IsProbabilityMeasure m] : Kernel Y Y := by
  let : IsProbabilityMeasure (graphLaw r m) := graphLaw_probability r hr
  exact (graphLaw r m).condKernel

instance refineKernel_markov (r : Y → Y) (hr : Measurable r) (m : Measure Y)
    [IsProbabilityMeasure m] : IsMarkovKernel (refineKernel r hr m) := by
  unfold refineKernel
  let : IsProbabilityMeasure (graphLaw r m) := graphLaw_probability r hr
  infer_instance

theorem refining_joint (r : Y → Y) (hr : Measurable r) (m : Measure Y)
    [IsProbabilityMeasure m] : m.map r ⊗ₘ refineKernel r hr m = graphLaw r m := by
  rw [← graphLaw_fst r hr m]
  let : IsProbabilityMeasure (graphLaw r m) := graphLaw_probability r hr
  change (graphLaw r m).fst ⊗ₘ (graphLaw r m).condKernel = graphLaw r m
  exact Measure.disintegrate _ _

/-- Sample all levels by iterating the conditional refinement kernels. -/
def law (r : Y → Y) (hr : Measurable r) (M : ℕ → Measure Y)
    [∀ n, IsProbabilityMeasure (M n)] : Measure (ℕ → Y) :=
  VaryingGridLaw.law (M 0) (fun n ↦ refineKernel r hr (M (n+1)))

instance law_probability (r : Y → Y) (hr : Measurable r) (M : ℕ → Measure Y)
    [∀ n, IsProbabilityMeasure (M n)] : IsProbabilityMeasure (law r hr M) := by
  unfold law
  infer_instance

private theorem pair_of_eval (r : Y → Y) (hr : Measurable r) (M : ℕ → Measure Y)
    [∀ n, IsProbabilityMeasure (M n)] (n : ℕ)
    (hcompat : (M (n+1)).map r = M n)
    (heval : (law r hr M).map (fun a : ℕ → Y ↦ a n) = M n) :
    (law r hr M).map (fun a : ℕ → Y ↦ (a n,a (n+1))) = graphLaw r (M (n+1)) := by
  have hp := VaryingGridLaw.map_eval_pair (M 0) (fun k ↦ refineKernel r hr (M (k+1))) n
  change (law r hr M).map (fun a : ℕ → Y ↦ (a n, a (n+1))) =
    ((law r hr M).map (fun a : ℕ → Y ↦ a n)) ⊗ₘ refineKernel r hr (M (n+1)) at hp
  rw [heval, ← hcompat] at hp
  exact hp.trans (refining_joint r hr (M (n+1)))

/-- Each sampled level has exactly the prescribed grid law. -/
theorem map_level (r : Y → Y) (hr : Measurable r) (M : ℕ → Measure Y)
    [∀ n, IsProbabilityMeasure (M n)] (hcompat : ∀ n, (M (n+1)).map r = M n) (n : ℕ) :
    (law r hr M).map (fun a : ℕ → Y ↦ a n) = M n := by
  induction n with
  | zero => exact VaryingGridLaw.map_eval_zero (M 0) (fun k ↦ refineKernel r hr (M (k+1)))
  | succ n ih =>
    have hp := pair_of_eval r hr M n (hcompat n) ih
    have hmap : Measurable (fun a : ℕ → Y ↦ (a n, a (n+1))) :=
      (measurable_pi_apply n).prodMk (measurable_pi_apply (n+1))
    calc
      (law r hr M).map (fun a : ℕ → Y ↦ a (n+1)) =
          ((law r hr M).map (fun a : ℕ → Y ↦ (a n, a (n+1)))).snd := by
        unfold Measure.snd
        rw [Measure.map_map measurable_snd hmap]
        rfl
      _ = M (n+1) := by rw [hp, graphLaw_snd r hr]

/-- The joint law of adjacent levels is carried by the graph of restriction. -/
theorem map_pair (r : Y → Y) (hr : Measurable r) (M : ℕ → Measure Y)
    [∀ n, IsProbabilityMeasure (M n)] (hcompat : ∀ n, (M (n+1)).map r = M n) (n : ℕ) :
    (law r hr M).map (fun a : ℕ → Y ↦ (a n,a (n+1))) = graphLaw r (M (n+1)) :=
  pair_of_eval r hr M n (hcompat n) (map_level r hr M hcompat n)

/-- A single event of probability one carries all the adjacent refinement identities. -/
theorem ae_coherent (r : Y → Y) (hr : Measurable r) (M : ℕ → Measure Y)
    [∀ n, IsProbabilityMeasure (M n)] (hcompat : ∀ n, (M (n+1)).map r = M n) :
    ∀ᵐ a ∂law r hr M, ∀ n : ℕ, r (a (n+1)) = a n := by
  apply ae_all_iff.mpr
  intro n
  let G : Set (Y × Y) := {z | r z.2 = z.1}
  have hG : MeasurableSet G :=
    measurableSet_eq_fun (hr.comp measurable_snd) measurable_fst
  have hpair : Measurable (fun a : ℕ → Y ↦ (a n, a (n+1))) :=
    (measurable_pi_apply n).prodMk (measurable_pi_apply (n+1))
  apply ae_iff.mpr
  change (law r hr M) ((fun a : ℕ → Y ↦ (a n, a (n+1))) ⁻¹' Gᶜ) = 0
  have hgraph : Measurable (fun y ↦ (r y,y)) := hr.prodMk measurable_id
  rw [← Measure.map_apply hpair hG.compl, map_pair r hr M hcompat n, graphLaw,
    Measure.map_apply hgraph hG.compl]
  have hempty : (fun y ↦ (r y,y)) ⁻¹' Gᶜ = ∅ := by ext y; simp [G]
  rw [hempty, measure_empty]

end BCCK.CoherentGridLaw
