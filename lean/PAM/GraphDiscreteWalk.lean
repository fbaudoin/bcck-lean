module

public import PAM.GraphTransitionLaw

/-!
# An actual infinite discrete graph walk

Ionescu--Tulcea constructs the trajectory probability measure from the original
graph rows. The joint history/next-position law and all bounded expectations
are proved from this construction, rather than postulated as Markov properties.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Preorder
open scoped BigOperators ENNReal

noncomputable section

namespace PAM.GraphDiscreteWalk

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
variable (G : LocallyFiniteGraph.WeightedGraph V)

/-- The infinite discrete trajectory started at the fixed physical vertex x. -/
def law (x : V) : Measure (ℕ → V) :=
  Kernel.traj (X := fun _ : ℕ ↦ V) (GraphTransitionLaw.historyKernel G) 0 (fun _ ↦ x)

/-- The constructed trajectory law is a probability measure. -/
instance law_isProbability (x : V) : IsProbabilityMeasure (law G x) := by
  change IsProbabilityMeasure
    (Kernel.traj (X := fun _ : ℕ ↦ V) (GraphTransitionLaw.historyKernel G) 0 (fun _ ↦ x))
  infer_instance

/-- The joint finite-history and next-position law is the original transition extension. -/
theorem history_next_law (x : V) (n : ℕ) :
    (law G x).map (fun w ↦ (frestrictLe n w, w (n + 1))) =
      (law G x).map (frestrictLe n) ⊗ₘ GraphTransitionLaw.historyKernel G n := by
  rw [law, Kernel.traj_map_frestrictLe_apply]
  exact (Kernel.partialTraj_compProd_eq_map_traj (Nat.zero_le n)).symm

/-- Every bounded coordinate observable is genuinely integrable on the infinite walk. -/
theorem integrable_coordinate (x : V) (n : ℕ) (f : G.Bounded) :
    Integrable (fun w ↦ f (w n)) (law G x) :=
  GraphTransitionLaw.integrable_observable G _ (measurable_pi_apply n) f

/-- At time zero the constructed walk evaluates the original initial vertex. -/
theorem integral_zero (x : V) (f : G.Bounded) :
    (∫ w, f (w 0) ∂law G x) = f x := by
  rw [law, Kernel.integral_traj _ (integrable_coordinate G x 0 f).aestronglyMeasurable]
  simp [Function.updateFinset]

/-- One actual step transfers a bounded terminal observable through the original row. -/
theorem integral_succ (x : V) (n : ℕ) (f : G.Bounded) :
    (∫ w, f (w (n + 1)) ∂law G x) =
      ∫ w, G.boundedTransitionOperator f (w n) ∂law G x := by
  have hi := GraphTransitionLaw.integrable_observable G
    ((law G x).map (frestrictLe n) ⊗ₘ GraphTransitionLaw.historyKernel G n)
    measurable_snd f
  calc
    _ = ∫ z, f z.2 ∂(law G x).map
        (fun w ↦ (frestrictLe n w, w (n + 1))) := by
      exact (integral_map (μ := law G x)
        (φ := fun w ↦ (frestrictLe n w, w (n + 1)))
        (f := fun z ↦ f z.2)
        ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))).aemeasurable
        (Measurable.of_discrete.comp measurable_snd).aestronglyMeasurable).symm
    _ = ∫ z, f z.2 ∂((law G x).map (frestrictLe n) ⊗ₘ
        GraphTransitionLaw.historyKernel G n) := by rw [history_next_law]
    _ = ∫ w, ∫ y, f y ∂GraphTransitionLaw.historyKernel G n w
        ∂(law G x).map (frestrictLe n) := Measure.integral_compProd hi
    _ = ∫ w, G.boundedTransitionOperator f (w ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
        ∂(law G x).map (frestrictLe n) := by
      simp_rw [GraphTransitionLaw.integral_historyKernel]
    _ = _ := by
      exact integral_map (μ := law G x) (φ := frestrictLe n)
        (f := fun w : (i : Finset.Iic n) → V ↦ G.boundedTransitionOperator f
          (w ⟨n, Finset.mem_Iic.mpr le_rfl⟩)) (measurable_frestrictLe n).aemeasurable
        (Measurable.of_discrete.comp (measurable_pi_apply _)).aestronglyMeasurable

/-- All discrete-time expectations are the original bounded transition powers. -/
theorem integral_coordinate (x : V) (n : ℕ) (f : G.Bounded) :
    (∫ w, f (w n) ∂law G x) = (G.boundedTransitionOperator ^ n) f x := by
  induction n generalizing f with
  | zero => simpa using integral_zero G x f
  | succ n ih =>
    rw [integral_succ, ih, pow_succ, mul_apply_eq_comp]

end PAM.GraphDiscreteWalk
