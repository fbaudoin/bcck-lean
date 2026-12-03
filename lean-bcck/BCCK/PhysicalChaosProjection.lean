module
public import BCCK.VectorChaosProjection
public import BCCK.SampleL2Operator
public import BCCK.SampleL2TimeSections
public import BCCK.OriginalTemporalFubini
public import BCCK.PredictableVectorNoise
/-! # Actual physical sample projections are original vector chaos projections

Canonical joint scalar representatives identify every genuine temporal row.
Actual completed tensor density then proves that physical scalar-sample
projection commutes with the SAME original temporal reading and actual vector
coefficient extraction. Noise information of EVERY original predictable input
is derived, not assumed; projected predictability or a competitor moment bound
is neither required nor asserted.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped TensorProduct Topology ENNReal NNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.PhysicalChaosProjection
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) (P : Measure Ω) [SigmaFinite μ] [SigmaFinite P]
local notation "Time" => PAM.HilbertStepEnergy.timeMeasure
local notation "𝓣" => TemporalNoise.Space (Lp ℝ 2 μ)
local notation "Ξ" => SampleL2Sections.equivalence Time P μ
local notation "Θ" => OriginalTemporalFubini.equivalence (H := Lp ℝ 2 μ) P

/-- The genuine original time/sample product class of a pure random temporal row. -/
def physicalRow (h : 𝓣) (F : Lp ℝ 2 P) : Lp (Lp ℝ 2 μ) 2 ((Time).prod P) :=
  (Θ).symm (PAM.ScalarTensorLp.row P h F)

/-- The canonical JOINT scalar time/spatial representative of the original temporal vector. -/
def scalarRow (h : 𝓣) : Lp ℝ 2 ((Time).prod μ) :=
  NestedL2Equivalence.equivalence Time μ (PositiveTimeL2Equivalence.backward (Lp ℝ 2 μ) h)

/-- Actual sample sections of the pure temporal row retain the original scalar sample class. -/
theorem sample_physicalRow (h : 𝓣) (F : Lp ℝ 2 P) :
    ∀ᵐ q ∂(Time).prod μ, Ξ (physicalRow μ P h F) q = scalarRow μ h q • F := by
  let c : ℝ≥0 → Lp (Lp ℝ 2 μ) 2 P := fun t ↦ PAM.ScalarTensorLp.row P (h (t : ℝ)) F
  have hc : ∀ᵐ t ∂Time, (c t : Ω → Lp ℝ 2 μ) =ᵐ[P]
      (fun ω ↦ physicalRow μ P h F (t,ω)) := by
    have hp := Measure.ae_ae_of_ae_prod (OriginalTemporalFubini.inverse_row_original_ae P h F)
    filter_upwards [hp] with t ht
    have ht' : (fun ω ↦ physicalRow μ P h F (t,ω)) =ᵐ[P]
        (fun ω ↦ F ω • h (t : ℝ)) := ht
    exact (PAM.ScalarTensorLp.row_ae_eq P (h (t : ℝ)) F).trans ht'.symm
  have hs := SampleL2TimeSections.of_time_sections Time P μ (physicalRow μ P h F) c hc
  have hscalar := NestedL2Sections.embedding_sections Time μ
    (PositiveTimeL2Equivalence.backward (Lp ℝ 2 μ) h)
  have hb := Lp.coeFn_compMeasurePreserving h PositiveTimeL2Equivalence.measurePreserving_coe
  apply (Measure.ae_prod_iff_ae_ae
    ((Lp.stronglyMeasurable (Ξ (physicalRow μ P h F))).measurableSet_eq_fun
      ((Lp.stronglyMeasurable (scalarRow μ h)).smul stronglyMeasurable_const))).mpr
  filter_upwards [hs,hscalar,hb] with t hs hscalar hb
  have hcs := Measure.ae_ae_of_ae_prod
    (HilbertIntegrandFubini.equivalence_row_ae μ P (h (t : ℝ)) F)
  filter_upwards [hs,hscalar,hcs] with y hs hscalar hcs
  apply Lp.ext
  have hvalue : scalarRow μ h (t,y) = (h (t : ℝ) : X → ℝ) y :=
    hscalar.trans (congrArg (fun v : Lp ℝ 2 μ ↦ v y) hb)
  filter_upwards [hs,hcs,Lp.coeFn_smul (scalarRow μ h (t,y)) F] with ω hs hcs hmul
  simp only [Pi.smul_apply, smul_eq_mul] at hmul
  have hcomm : F ω • (h (t : ℝ) : X → ℝ) y = scalarRow μ h (t,y) * F ω := by
    rw [← hvalue]
    exact mul_comm _ _
  exact hs.trans (hcs.trans (hcomm.trans hmul.symm))

/-- EVERY actual bounded scalar sample operator acts on the SAME pure original temporal row. -/
theorem operator_physicalRow (L : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P) (h : 𝓣) (F : Lp ℝ 2 P) :
    SampleL2Operator.operator Time P μ L (physicalRow μ P h F) = physicalRow μ P h (L F) := by
  apply (Ξ).injective
  apply Lp.ext
  have hl := SampleL2Operator.weighted_sections Time P μ L (physicalRow μ P h F)
    (scalarRow μ h) (fun _ ↦ F) (sample_physicalRow μ P h F)
  filter_upwards [hl,sample_physicalRow μ P h (L F)] with q hl hr
  exact hl.trans hr.symm

variable [P.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))
local instance noiseSigma_fact : Fact (GivenNoiseSigma.sourceSigma D ≤ ‹MeasurableSpace Ω›) :=
  ⟨GivenNoiseSigma.sourceSigma_le D⟩

/-- Physical sample projection is actual original vector projection after temporal reading. -/
theorem operator_source (n : ℕ) (F : WienerVectorNoise.Space D) :
    letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    SampleL2Operator.operator Time P μ (ScalarChaosProjection.projection D basis n)
      ((Θ).symm F.val) = (Θ).symm (VectorChaosProjection.projection D basis n F).val := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let L : WienerVectorNoise.Space D →L[ℝ] Lp (Lp ℝ 2 μ) 2 ((Time).prod P) :=
    (SampleL2Operator.operator Time P μ (ScalarChaosProjection.projection D basis n)).comp
      ((Θ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (WienerVectorNoise.Space D).subtypeL)
  let R : WienerVectorNoise.Space D →L[ℝ] Lp (Lp ℝ 2 μ) 2 ((Time).prod P) :=
    (Θ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((WienerVectorNoise.Space D).subtypeL.comp (VectorChaosProjection.projection D basis n))
  change L F = R F
  apply VectorChaosProjection.eq_of_tensor_rows (WienerVectorNoise.realization D) L R _ F
  intro h G
  change SampleL2Operator.operator Time P μ (ScalarChaosProjection.projection D basis n)
      ((Θ).symm (VectorChaosProjection.row D h G).val) =
        (Θ).symm (VectorChaosProjection.projection D basis n (VectorChaosProjection.row D h G)).val
  have hl := congrArg
    (fun v : Lp 𝓣 2 P ↦ SampleL2Operator.operator Time P μ
      (ScalarChaosProjection.projection D basis n) ((Θ).symm v))
    (VectorChaosProjection.row_ambient D h G)
  have hr := congrArg (fun v : WienerVectorNoise.Space D ↦ (Θ).symm v.val)
    (VectorChaosProjection.projection_row D basis n h G)
  have hr' := congrArg (fun v : Lp 𝓣 2 P ↦ (Θ).symm v)
    (VectorChaosProjection.row_ambient D h (ScalarChaosProjection.noiseGrade D basis n G))
  have hm := operator_physicalRow μ P (ScalarChaosProjection.projection D basis n) h G.val
  have hscalar := congrArg (physicalRow μ P h)
    (ScalarChaosProjection.projection_noise D basis n G)
  exact hl.trans (hm.trans (hscalar.trans (hr.trans hr').symm))

end BCCK.PhysicalChaosProjection

namespace BCCK.PhysicalChaosProjection
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))

/-- EVERY original predictable input has the actual physical/vector projection diagram. -/
theorem reading_operator (n : ℕ) (u : GivenChronologicalCreation.Target D) :
    letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    OriginalTemporalFubini.equivalence (H := Lp ℝ 2 μ) P
      (SampleL2Operator.operator PAM.HilbertStepEnergy.timeMeasure P μ
        (ScalarChaosProjection.projection D basis n) u.val) =
      (VectorChaosProjection.projection D basis n
        ⟨ChronologicalDivergenceSeries.reading D u,
          PredictableVectorNoise.reading_mem D basis u⟩).val := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let F : WienerVectorNoise.Space D :=
    ⟨ChronologicalDivergenceSeries.reading D u, PredictableVectorNoise.reading_mem D basis u⟩
  let Θ := OriginalTemporalFubini.equivalence (H := Lp ℝ 2 μ) P
  let L := SampleL2Operator.operator PAM.HilbertStepEnergy.timeMeasure P μ
    (ScalarChaosProjection.projection D basis n)
  have hu : (Θ).symm F.val = u.val := by
    change (Θ).symm ((Θ) u.val) = u.val
    exact (Θ).symm_apply_apply u.val
  have he := operator_source μ P D basis n F
  have he' : L u.val = (Θ).symm (VectorChaosProjection.projection D basis n F).val :=
    (congrArg L hu).symm.trans he
  exact (congrArg Θ he').trans ((Θ).apply_symm_apply _)

end BCCK.PhysicalChaosProjection
