module
public import BCCK.GivenFiniteAdaptedIntegral

/-! # Original adapted-integrand brackets retain the exact pathwise real-time energy -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace BCCK.GivenAdaptedPathBracket

open PAM.HilbertStepEnergy (timeMeasure)
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data H Ω P)

/-- Exact change of variable on the original finite interval, for any actual nonnegative power integrand. -/
theorem measurePreserving_finite_time (T : ℝ≥0) : MeasurePreserving NNReal.toReal
    (timeMeasure.restrict (Ioc 0 T)) (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) := by
  have h := PositiveTimeL2Equivalence.measurePreserving_coe.restrict_preimage
    (measurableSet_Ioc (a := (0 : ℝ)) (b := (T : ℝ)))
  have hpre : NNReal.toReal ⁻¹' Ioc (0 : ℝ) (T : ℝ) = Ioc 0 T := by
    ext t
    simp only [mem_preimage,mem_Ioc,NNReal.coe_pos,NNReal.coe_le_coe]
  rw [hpre,TemporalNoise.timeMeasure,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Ioi_self] at h
  exact h

variable (u : ℝ≥0 → Ω → H) (T : ℝ≥0)
  (hu : StronglyMeasurable (fun q : ℝ × Ω ↦ u q.1.toNNReal q.2))
  (ha : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
    AEStronglyMeasurable[D.filtration r.toNNReal] (u r.toNNReal) P)
  (hT : MemLp (fun q : ℝ × Ω ↦ u q.1.toNNReal q.2) 2
    ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod P))

local notation "U" => GivenFiniteAdaptedIntegral.cutoff u T
local notation "V" => GivenAdaptedIntegral.representative D U
local notation "ν" => timeMeasure.restrict (Ioc 0 T)
local notation "νR" => volume.restrict (Ioc (0 : ℝ) (T : ℝ))

include hu ha hT in
/-- Finite-horizon product-a.e. equality of the actual predictable representative. -/
theorem representative_ae_finite :
    (fun q : ℝ≥0 × Ω ↦ V q.1 q.2) =ᵐ[(ν).prod P] (fun q ↦ u q.1 q.2) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have h := GivenAdaptedIntegral.representative_ae D U
    (GivenFiniteAdaptedIntegral.stronglyMeasurable_cutoff u T hu)
    (GivenFiniteAdaptedIntegral.adapted_cutoff D u T ha)
    (GivenFiniteAdaptedIntegral.memLp_cutoff D u T hT)
  have hm : (νR).prod P ≤ TemporalNoise.timeMeasure.prod P :=
    Measure.prod_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) le_rfl
  have hs := (GivenAdaptedIntegral.measurePreserving_finite D T).quasiMeasurePreserving.ae_eq_comp
    (h.filter_mono (ae_mono hm))
  have ht : ∀ᵐ q : ℝ≥0 × Ω ∂(ν).prod P, q.1 ∈ Ioc 0 T :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).mpr
      ((ae_restrict_mem measurableSet_Ioc).mono (fun _ h ↦ Eventually.of_forall (fun _ ↦ h)))
  filter_upwards [hs,ht] with q hq hqt
  simpa only [Function.comp_apply, Real.toNNReal_coe, GivenFiniteAdaptedIntegral.cutoff,
    ite_eq_left hqt.2] using hq

include hu ha hT in
/-- The Itô bracket of the actual predictable representative equals the
original supplied field's real-time bracket, on the same original (P). -/
theorem bracket_ae :
    (fun ω ↦ ∫ s in Ioc 0 T, ‖V s ω‖^2 ∂timeMeasure) =ᵐ[P]
      (fun ω ↦ ∫ s in Ioc (0 : ℝ) (T : ℝ), ‖u s.toNNReal ω‖^2) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by
    rw [PAM.HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
  have hr := representative_ae_finite D u T hu ha hT
  have hs : MeasurePreserving (Prod.swap : Ω × ℝ≥0 → ℝ≥0 × Ω)
      (P.prod ν) ((ν).prod P) := Measure.measurePreserving_swap
  have hsections := Measure.ae_ae_of_ae_prod (hs.quasiMeasurePreserving.ae_eq_comp hr)
  filter_upwards [hsections] with ω hω
  calc
    _ = ∫ s in Ioc 0 T, ‖u s ω‖^2 ∂timeMeasure :=
      integral_congr_ae (hω.mono (fun s h ↦ congrArg (fun x : H ↦ ‖x‖^2) h))
    _ = _ := by
      have hmap := (measurePreserving_finite_time T).integral_comp
        NNReal.isClosedEmbedding_coe.measurableEmbedding (fun s : ℝ ↦ ‖u s.toNNReal ω‖^2)
      simpa only [Function.comp_apply, Real.toNNReal_coe] using hmap

end BCCK.GivenAdaptedPathBracket
