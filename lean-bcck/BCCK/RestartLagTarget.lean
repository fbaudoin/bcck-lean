module
public import BCCK.RestartLagLp
public import BCCK.RestartPredictableLag

/-! Actual predictable elapsed-time translation on the unchanged noise and sample law. -/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.RestartLagTarget

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
    (D : IsonormalData.Data H Ω P) (a : ℝ≥0)
local notation "S" => TemporalExtension.shift (a:ℝ) a.property
local notation "D'" => IsonormalTimeTransport.data D (S)
local notation "ν" => PAM.HilbertStepEnergy.timeMeasure
local notation "μ" => (ν).prod P
local notation "A" => Ioi a ×ˢ (univ : Set Ω)
local notation "hA" => measurableSet_Ioi.prod MeasurableSet.univ

/-- The actual physical predictable lift, retaining the original entire H. -/
def shift : GivenChronologicalCreation.Target (D') →ₗᵢ[ℝ] GivenChronologicalCreation.Target D := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let U : Lp H 2 μ →ₗᵢ[ℝ] Lp H 2 μ := RestartLagLp.productShift P a
  refine { toFun f := ⟨U f.val,?_⟩, map_add' := ?_, map_smul' := ?_, norm_map' := ?_ }
  · apply mem_lpMeas_iff_aestronglyMeasurable.mpr
    have hf := mem_lpMeas_iff_aestronglyMeasurable.mp f.property
    have hg : StronglyMeasurable[D.filtration.predictable]
        ((A).indicator (fun q : ℝ≥0 × Ω ↦ hf.mk f.val (q.1-a,q.2))) :=
      (hf.stronglyMeasurable_mk.comp_measurable (RestartPredictableLag.measurable_lag D a)).indicator
        (measurableSet_predictable_Ioi_prod MeasurableSet.univ)
    refine hg.aestronglyMeasurable.congr ?_
    have hcut := (ae_restrict_iff' hA).mp
      ((RestartLagLp.preserving_product P a).quasiMeasurePreserving.ae_eq_comp hf.ae_eq_mk)
    filter_upwards [RestartLagLp.productShift_ae P a f.val,hcut] with q hq hcut
    change (A).indicator _ q = U f.val q
    rw [hq]
    by_cases h : q ∈ (A)
    · rw [indicator_of_mem h,indicator_of_mem h]
      exact (hcut h).symm
    · rw [indicator_of_notMem h,indicator_of_notMem h]
  · intro f g
    exact Subtype.ext (U.map_add f.val g.val)
  · intro c f
    exact Subtype.ext (U.map_smul c f.val)
  · intro f
    exact U.norm_map f.val

/-- The original predictable lift has exactly the original zero-filled physical time representative. -/
theorem shift_ae (f : GivenChronologicalCreation.Target (D')) :
    (shift D a f).val =ᵐ[μ] (A).indicator (fun q ↦ f.val (q.1-a,q.2)) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact RestartLagLp.productShift_ae P a f.val

end BCCK.RestartLagTarget
