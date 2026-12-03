module

public import BCCK.StandardBrownianContinuousLaw
public import BCCK.GasketSimulationMesh

/-! # Independent standard Brownian drivers at the actual active vertices -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

namespace BCCK.GasketSimulationBrownian

/-- Precisely the stage-nine active vertices of the figure mesh. -/
abbrev Active := ↥GasketSimulationMesh.active

/-- One full continuous trajectory per actual active vertex. -/
abbrev Sample := Active → C(ℝ≥0, ℝ)

/-- The finite product of the concrete isonormal-derived standard path law. -/
def law : Measure Sample :=
  Measure.pi (fun _ : Active ↦ (StandardBrownianContinuousLaw.law : Measure C(ℝ≥0, ℝ)))

instance law_probability : IsProbabilityMeasure law := by
  unfold law
  infer_instance

/-- The standard Brownian driver at a vertex is the corresponding path coordinate. -/
def driver (i : Active) (t : ℝ≥0) (ω : Sample) : ℝ := ω i t

/-- Each driver has jointly measurable time and sample evaluations. -/
theorem driver_measurable (i : Active) : Measurable (Function.uncurry (driver i)) :=
  measurable_uncurry_of_continuous_of_measurable (fun ω ↦ (ω i).continuous)
    (fun t ↦ (continuous_eval_const t).measurable.comp (measurable_pi_apply i))

/-- The entire continuous trajectories are mutually independent. -/
theorem independent_paths : iIndepFun (fun (i : Active) (ω : Sample) ↦ ω i) law :=
  iIndepFun_pi (X := fun _ : Active ↦ id) (fun _ ↦ aemeasurable_id)

/-- Every coordinate of the actual finite product is standard Brownian. -/
theorem brownian (i : Active) : IsBrownianReal (driver i) law := by
  refine ⟨⟨fun I ↦ ?_⟩, Filter.Eventually.of_forall (fun ω ↦ (ω i).continuous)⟩
  have hcoord := measurePreserving_eval
    (fun _ : Active ↦ (StandardBrownianContinuousLaw.law : Measure C(ℝ≥0, ℝ))) i
  exact (StandardBrownianContinuousLaw.brownian.toIsPreBrownianReal.hasLaw I).comp hcoord.hasLaw

/-- At each active vertex the increments on consecutive time intervals are independent. -/
theorem independent_increments (i : Active) : HasIndepIncrements (driver i) law :=
  (brownian i).toIsPreBrownianReal.hasIndepIncrements

/-- The actual vertex increments have variance exactly equal to elapsed time. -/
theorem increment_law (i : Active) (s t : ℝ≥0) (hst : s ≤ t) :
    HasLaw (driver i t - driver i s) (gaussianReal 0 (t-s)) law := by
  have he : nndist (t:ℝ) (s:ℝ) = t-s := by
    apply NNReal.eq
    change dist (t:ℝ) (s:ℝ) = ((t-s:ℝ≥0):ℝ)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (s:ℝ) ≤ t from hst)),
      NNReal.coe_sub hst]
  rw [← he]
  exact (brownian i).toIsPreBrownianReal.hasLaw_sub t s

/-- All the finite drivers start at zero on a common full-measure event. -/
theorem starts_zero : ∀ᵐ ω ∂law, ∀ i : Active, driver i 0 ω = 0 :=
  ae_all_iff.mpr (fun i ↦ (brownian i).toIsPreBrownianReal.eval_zero_ae_eq_zero)

/-- The product uses exactly the active vertex count of the source scheme. -/
theorem driver_count : Fintype.card Active = 29524 :=
  (Fintype.card_coe GasketSimulationMesh.active).trans GasketSimulationMesh.active_card

end BCCK.GasketSimulationBrownian
