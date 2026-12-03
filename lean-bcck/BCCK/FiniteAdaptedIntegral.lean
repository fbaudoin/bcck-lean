module

public import BCCK.AdaptedStochasticIntegral

/-! # Adapted stochastic integration from one original finite-horizon energy bound

A literal terminal cutoff derives every needed local energy condition from the
single original horizon. The construction retains the original field on that
horizon and imposes no integrability requirement beyond it.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.FiniteAdaptedIntegral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
variable (u : ℝ≥0 → IsonormalConstruction.Sample ι → H) (T : ℝ≥0)

/-- Literal deterministic terminal cutoff of the original adapted field. -/
def cutoff (t : ℝ≥0) (ω : IsonormalConstruction.Sample ι) : H := if t ≤ T then u t ω else 0

omit [CompleteSpace H] in
/-- The cutoff retains actual strong adaptation under the same original filtration. -/
theorem stronglyAdapted_cutoff (ha : StronglyAdapted (PredictableSigma.filtration basis) u) :
    StronglyAdapted (PredictableSigma.filtration basis) (cutoff u T) := by
  intro t
  change StronglyMeasurable[PredictableSigma.filtration basis t]
    (fun ω ↦ if t ≤ T then u t ω else 0)
  by_cases ht : t ≤ T
  · simp only [ht, ite_true]
    exact ha t
  · simp only [ht, ite_false]
    exact stronglyMeasurable_const

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Actual joint strong measurability of the same deterministic cutoff. -/
theorem stronglyMeasurable_cutoff
    (hu : StronglyMeasurable (fun p : ℝ × IsonormalConstruction.Sample ι ↦ u p.1.toNNReal p.2)) :
    StronglyMeasurable (fun p : ℝ × IsonormalConstruction.Sample ι ↦ cutoff u T p.1.toNNReal p.2) := by
  have hm : MeasurableSet {p : ℝ × IsonormalConstruction.Sample ι | p.1.toNNReal ≤ T} :=
    measurableSet_le (continuous_real_toNNReal.measurable.comp measurable_fst) measurable_const
  exact hu.ite hm stronglyMeasurable_const

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Under original positive-time measure the cutoff is a literal measurable time indicator. -/
theorem cutoff_eq_indicator :
    (fun p : ℝ × IsonormalConstruction.Sample ι ↦ cutoff u T p.1.toNNReal p.2) =
      (Iic (T : ℝ) ×ˢ univ).indicator (fun p ↦ u p.1.toNNReal p.2) := by
  funext p
  by_cases ht : p.1 ≤ T
  · simp only [cutoff, Real.toNNReal_le_iff_le_coe.mpr ht, ite_true,
      indicator_of_mem (show p ∈ Iic (T : ℝ) ×ˢ univ from ⟨ht, mem_univ _⟩)]
  · simp only [cutoff, show ¬p.1.toNNReal ≤ T from fun h ↦ ht (Real.toNNReal_le_iff_le_coe.mp h),
      ite_false, indicator_of_notMem (show p ∉ Iic (T : ℝ) ×ˢ univ from fun h ↦ ht h.1)]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- One original finite-horizon energy condition gives genuine global L² for the cutoff. -/
theorem memLp_cutoff_global
    (hT : MemLp (fun p : ℝ × IsonormalConstruction.Sample ι ↦ u p.1.toNNReal p.2) 2
      ((volume.restrict (Ioc (0 : ℝ) T)).prod (IsonormalConstruction.law ι))) :
    MemLp (fun p : ℝ × IsonormalConstruction.Sample ι ↦ cutoff u T p.1.toNNReal p.2) 2
      PredictableSigma.physicalMeasure := by
  rw [cutoff_eq_indicator]
  apply (memLp_indicator_iff_restrict (measurableSet_Iic.prod MeasurableSet.univ).nullMeasurableSet).mpr
  rw [PredictableSigma.physicalMeasure, ← Measure.restrict_prod_eq_prod_univ,
    TemporalNoise.timeMeasure, Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
  exact hT

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- All local energy bounds needed for the actual construction follow from that one original horizon. -/
theorem memLp_cutoff_local
    (hT : MemLp (fun p : ℝ × IsonormalConstruction.Sample ι ↦ u p.1.toNNReal p.2) 2
      ((volume.restrict (Ioc (0 : ℝ) T)).prod (IsonormalConstruction.law ι))) (t : ℝ≥0) :
    MemLp (fun p : ℝ × IsonormalConstruction.Sample ι ↦ cutoff u T p.1.toNNReal p.2) 2
      ((volume.restrict (Ioc (0 : ℝ) t)).prod (IsonormalConstruction.law ι)) :=
  (memLp_cutoff_global u T hT).mono_measure
    (Measure.prod_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) le_rfl)

variable
  (hu : StronglyMeasurable (fun p : ℝ × IsonormalConstruction.Sample ι ↦ u p.1.toNNReal p.2))
  (ha : StronglyAdapted (PredictableSigma.filtration basis) u)
  (hT : MemLp (fun p : ℝ × IsonormalConstruction.Sample ι ↦ u p.1.toNNReal p.2) 2
    ((volume.restrict (Ioc (0 : ℝ) T)).prod (IsonormalConstruction.law ι)))

/-- The actual continuous integral constructed from only the original fixed-horizon data. -/
def process : ℝ≥0 → IsonormalConstruction.Sample ι → ℝ :=
  AdaptedStochasticIntegral.process basis (cutoff u T) (stronglyMeasurable_cutoff u T hu)
    (stronglyAdapted_cutoff basis u T ha) (memLp_cutoff_local u T hT)

/-- Every selected finite-horizon integral sample path is continuous. -/
theorem continuous_process (ω : IsonormalConstruction.Sample ι) :
    Continuous (fun t ↦ process basis u T hu ha hT t ω) :=
  AdaptedStochasticIntegral.continuous_process basis _ _ _ _ ω

/-- Actual joint measurability of the constructed finite-horizon integral. -/
theorem measurable_process : Measurable (Function.uncurry (process basis u T hu ha hT)) :=
  AdaptedStochasticIntegral.measurable_process basis _ _ _ _

/-- Actual square integrability of every finite-time section under the unchanged law. -/
theorem memLp_process (t : ℝ≥0) : MemLp (process basis u T hu ha hT t) 2 (IsonormalConstruction.law ι) :=
  AdaptedStochasticIntegral.memLp_process basis _ _ _ _ t

/-- The actual finite-horizon construction is a genuine martingale on the original filtration. -/
theorem martingale_process : Martingale (process basis u T hu ha hT)
    (PredictableSigma.filtration basis) (IsonormalConstruction.law ι) :=
  AdaptedStochasticIntegral.martingale_process basis _ _ _ _

/-- Literal original-field energy at every time up to the one supplied terminal horizon. -/
theorem process_energy (t : ℝ≥0) (htT : t ≤ T) :
    (∫ ω, process basis u T hu ha hT t ω ^ 2 ∂IsonormalConstruction.law ι) =
      ∫ ω, (∫ r in Ioc (0 : ℝ) (t : ℝ), ‖u r.toNNReal ω‖ ^ 2) ∂IsonormalConstruction.law ι := by
  have he := AdaptedStochasticIntegral.process_energy basis (cutoff u T)
    (stronglyMeasurable_cutoff u T hu) (stronglyAdapted_cutoff basis u T ha)
    (memLp_cutoff_local u T hT) t
  refine he.trans ?_
  apply integral_congr_ae
  filter_upwards [] with ω
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  have hrT : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr (hr.2.trans htT)
  simp only [cutoff, hrT, ite_true]

end BCCK.FiniteAdaptedIntegral
