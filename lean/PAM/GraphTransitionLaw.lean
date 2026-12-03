module

public import PAM.BoundedGenerator
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Probability laws for the original graph transition

The one-step law uses the full conductance row, including loops. Its kernel can be
iterated on the space of infinite discrete trajectories. All spatial masses and
the normalization of the existing bounded transition operator are retained.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace PAM.GraphTransitionLaw

variable {V : Type*} (G : LocallyFiniteGraph.WeightedGraph V)

/-- The original normalized conductance row as an actual probability mass function. -/
def step (x : V) : PMF V :=
  PMF.ofFinset (fun y ↦ ENNReal.ofReal (G.transition x y)) (G.neighbors x)
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ G.transition_nonneg x y),
      G.sum_transition, ENNReal.ofReal_one])
    (fun y hy ↦ by simp [LocallyFiniteGraph.WeightedGraph.transition,
      G.conductance_eq_zero_of_not_mem_neighbors hy])

/-- Every atom is the original transition probability, including the loop atom. -/
@[simp] theorem step_apply (x y : V) :
    step G x y = ENNReal.ofReal (G.transition x y) := rfl

variable [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Bounded physical functions are integrable under every finite spatial measure. -/
theorem integrable_bounded (μ : Measure V) [IsFiniteMeasure μ] (f : G.Bounded) :
    Integrable f μ :=
  ⟨Measurable.of_discrete.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall fun y ↦
      lp.norm_apply_le_norm ENNReal.top_ne_zero f y)⟩

/-- Bounded observables of measurable vertex variables have genuine finite integrals. -/
theorem integrable_observable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {Z : Ω → V} (hZ : Measurable Z)
    (f : G.Bounded) : Integrable (fun ω ↦ f (Z ω)) μ :=
  ⟨(Measurable.of_discrete.comp hZ).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall fun ω ↦
      lp.norm_apply_le_norm ENNReal.top_ne_zero f (Z ω))⟩

/-- The one-step expectation is exactly the existing normalized transition operator. -/
theorem integral_step (x : V) (f : G.Bounded) :
    (∫ y, f y ∂(step G x).toMeasure) = G.boundedTransitionOperator f x := by
  classical
  rw [PMF.integral_eq_tsum _ _ (integrable_bounded G _ f)]
  simp only [step_apply, ENNReal.toReal_ofReal (G.transition_nonneg _ _)]
  rw [tsum_eq_sum (s := G.neighbors x) (fun y hy ↦ by
    simp [LocallyFiniteGraph.WeightedGraph.transition,
      G.conductance_eq_zero_of_not_mem_neighbors hy])]
  rfl

/-- The original graph row as a measurable Markov kernel. -/
def kernel : Kernel V V where
  toFun x := (step G x).toMeasure
  measurable' := Measurable.of_discrete

/-- Each graph row has total probability one. -/
instance kernel_isMarkov : IsMarkovKernel (kernel G) :=
  ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (step G x).toMeasure)⟩

/-- A finite history is extended using its last vertex and the original graph row. -/
def historyKernel (n : ℕ) : Kernel ((i : Finset.Iic n) → V) V :=
  (kernel G).comap (fun w ↦ w ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (by fun_prop)

/-- The history extension is a probability kernel. -/
instance historyKernel_isMarkov (n : ℕ) : IsMarkovKernel (historyKernel G n) :=
  inferInstanceAs (IsMarkovKernel ((kernel G).comap _ _))

/-- The history transition expectation depends only on the current physical vertex. -/
theorem integral_historyKernel (n : ℕ) (w : (i : Finset.Iic n) → V) (f : G.Bounded) :
    (∫ y, f y ∂historyKernel G n w) =
      G.boundedTransitionOperator f (w ⟨n, Finset.mem_Iic.mpr le_rfl⟩) :=
  integral_step G _ f

end PAM.GraphTransitionLaw
