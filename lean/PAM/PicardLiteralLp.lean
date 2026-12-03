module

public import PAM.PicardLiteralSpatial
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Genuine finite-coordinate L² heat kernels

Each literal finite-coordinate chronological coefficient, and its actual
spatial tensor contribution, belongs to deterministic finite-product time L².
Membership is proved from actual time support and heat-chain continuity. This
is independent of Picard random variables and multiple-integral identification.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal BigOperators

noncomputable section

namespace PAM.PicardLiteralLp

/-- The actual n-fold nonnegative Lebesgue time measure, including order zero. -/
def timeMeasure (n : ℕ) : Measure (Fin n → ℝ≥0) :=
  Measure.pi (fun _ : Fin n ↦ HilbertStepEnergy.timeMeasure)

/-- A bounded actual integration-time cube. -/
def cube (n : ℕ) (t : ℝ≥0) : Set (Fin n → ℝ≥0) :=
  Set.pi Set.univ (fun _ ↦ Ioc 0 t)

/-- The finite-product time cube has finite original Lebesgue measure. -/
theorem measure_cube_ne_top (n : ℕ) (t : ℝ≥0) : timeMeasure n (cube n t) ≠ ∞ := by
  rw [timeMeasure, cube, Measure.pi_pi]
  exact ENNReal.prod_ne_top (fun _ _ ↦ by
    rw [HilbertStepEnergy.timeMeasure_Ioc]
    exact ENNReal.ofReal_ne_top)

/-- Chronological support is contained in its original bounded time cube. -/
theorem simplex_subset_cube (n : ℕ) (t : ℝ≥0) :
    PicardLiteralKernel.simplex n t ⊆ cube n t := by
  intro s hs
  exact fun i _ ↦ ⟨(hs.1 i).1, (hs.1 i).2.le⟩

/-- A continuous amplitude restricted to the actual chronological simplex is
in genuine finite-product time L². No coefficient bound is supplied as a premise. -/
theorem memLp_simplex_indicator (n : ℕ) (t : ℝ≥0)
    (a : (Fin n → ℝ≥0) → ℝ) (ha : Continuous a) :
    MemLp ((PicardLiteralKernel.simplex n t).indicator a) 2 (timeMeasure n) := by
  have hK : IsCompact (Set.pi Set.univ (fun _ : Fin n ↦ Icc (0 : ℝ≥0) t)) :=
    isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  have hm : MeasurableSet (cube n t) := MeasurableSet.pi (Set.to_countable Set.univ) (fun _ _ ↦ measurableSet_Ioc)
  have hc := memLp_indicator_const (μ := timeMeasure n) 2 hm.nullMeasurableSet C
    (Or.inr (measure_cube_ne_top n t))
  refine hc.mono ((ha.stronglyMeasurable.indicator
    (PicardLiteralKernel.measurableSet_simplex n t)).aestronglyMeasurable) ?_
  apply Filter.Eventually.of_forall
  intro s
  by_cases hs : s ∈ PicardLiteralKernel.simplex n t
  · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (simplex_subset_cube n t hs)]
    apply (hC s ?_).trans (le_abs_self C)
    exact fun i _ ↦ ⟨(hs.1 i).1.le, (hs.1 i).2.le⟩
  · rw [Set.indicator_of_notMem hs, norm_zero]
    exact norm_nonneg _

variable {V : Type*} (G : LocallyFiniteGraph.WeightedGraph V)

/-- The literal supported physical heat chain has actual L² membership. -/
theorem memLp_orderedPhysical (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0)
    (x : V) (y : Fin n → V) :
    MemLp (PicardLiteralKernel.orderedPhysical G β f n t x y) 2 (timeMeasure n) := by
  apply memLp_simplex_indicator
  exact (PicardLiteralKernel.continuous_physicalAmplitude G β f n y x).comp
    (continuous_id.prodMk continuous_const)

/-- The literal supported manuscript q-chain has actual L² membership. -/
theorem memLp_orderedQ (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0)
    (x : V) (y : Fin n → V) :
    MemLp (PicardLiteralKernel.orderedQ G β f n t x y) 2 (timeMeasure n) := by
  apply memLp_simplex_indicator
  exact (PicardLiteralKernel.continuous_qAmplitude G β f n y x).comp
    (continuous_id.prodMk continuous_const)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- A finite original-coordinate literal tensor contribution is a genuine
spatial-tensor-valued deterministic L² kernel. -/
theorem memLp_term (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0)
    (x : V) (y : Fin n → V) :
    MemLp (PicardLiteralSpatial.term G N β f n t x y) 2 (timeMeasure n) := by
  exact (memLp_orderedPhysical G β f n t x y).continuousLinearMap_comp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (PicardLiteralSpatial.atom G N n y))

/-- The actual literal coordinate kernel as a deterministic L² equivalence class,
constructed without applying an inverse stochastic integral. -/
def coordinateKernel (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0)
    (x : V) (y : Fin n → V) :
    Lp (OrderedWienerTensor.HilbertPower (PicardLiteralSpatial.Spatial G N) n) 2 (timeMeasure n) :=
  (memLp_term G N β f n t x y).toLp (PicardLiteralSpatial.term G N β f n t x y)

/-- The deterministic kernel class retains its literal physical tensor representative. -/
theorem coordinateKernel_ae_eq (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0)
    (x : V) (y : Fin n → V) :
    coordinateKernel G N β f n t x y =ᵐ[timeMeasure n]
      PicardLiteralSpatial.term G N β f n t x y :=
  (memLp_term G N β f n t x y).coeFn_toLp

end PAM.PicardLiteralLp
