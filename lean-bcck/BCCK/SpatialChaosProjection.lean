module
public import BCCK.PhysicalChaosProjection
public import BCCK.GivenSpatialTimeSections

/-! # Scalar chaos projection under an isometric spatial realization

The original vector chaos projection acts on the sample coordinate of the
actual spatial realization. The spatial isometry need not be onto.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal NNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BCCK.SpatialChaosProjection
variable {X H Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (μ : Measure X) [SigmaFinite μ] {P : Measure Ω} [P.IsComplete]
  (J : H →ₗᵢ[ℝ] Lp ℝ 2 μ) (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

local notation "Time" => PAM.HilbertStepEnergy.timeMeasure
local notation "𝓣" => TemporalNoise.Space H
local notation "Θ" => OriginalTemporalFubini.equivalence (H := H) P
local notation "R" => GivenSpatialTimeSections.read μ J D

omit [P.IsComplete] in
/-- Realization of an original pure temporal and random tensor row. -/
theorem read_row (h : 𝓣) (F : Lp ℝ 2 P) :
    letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    ∀ᵐ q ∂(Time).prod μ, R ((Θ).symm (PAM.ScalarTensorLp.row P h F)) q =
      HilbertFieldRealization.product Time μ J (PositiveTimeL2Equivalence.backward H h) q • F := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let u := (Θ).symm (PAM.ScalarTensorLp.row P h F)
  let f := HilbertFieldRealization.nested ((Time).prod P) μ J u
  let c : ℝ≥0 → Lp (Lp ℝ 2 μ) 2 P :=
    fun t ↦ PAM.ScalarTensorLp.row P (J (h (t : ℝ))) F
  let g := PositiveTimeL2Equivalence.backward H h
  have hu := Measure.ae_ae_of_ae_prod (OriginalTemporalFubini.inverse_row_original_ae P h F)
  have hf := Measure.ae_ae_of_ae_prod
    (HilbertFieldRealization.nestedLinear_ae ((Time).prod P) μ J u)
  have hc : ∀ᵐ t ∂Time, (c t : Ω → Lp ℝ 2 μ) =ᵐ[P] (fun ω ↦ f (t,ω)) := by
    filter_upwards [hu, hf] with t ht hft
    filter_upwards [PAM.ScalarTensorLp.row_ae_eq P (J (h (t : ℝ))) F, ht, hft]
      with ω hr hω hfw
    exact hr.trans (((J.map_smul (F ω) (h (t : ℝ))).symm.trans (congrArg J hω).symm).trans hfw.symm)
  have hs := SampleL2TimeSections.of_time_sections Time P μ f c hc
  have hg := NestedL2Sections.hilbert_sections Time μ J g
  have hb := Lp.coeFn_compMeasurePreserving h PositiveTimeL2Equivalence.measurePreserving_coe
  apply (Measure.ae_prod_iff_ae_ae
    ((Lp.stronglyMeasurable (R u)).measurableSet_eq_fun
      ((Lp.stronglyMeasurable (HilbertFieldRealization.product Time μ J g)).smul
        stronglyMeasurable_const))).mpr
  filter_upwards [hs, hg, hb] with t hst hgt hbt
  have hrow := Measure.ae_ae_of_ae_prod
    (HilbertIntegrandFubini.equivalence_row_ae μ P (J (h (t : ℝ))) F)
  filter_upwards [hst, hgt, hrow] with x hsx hgx hrx
  apply Lp.ext
  filter_upwards [hsx, hrx,
    Lp.coeFn_smul (HilbertFieldRealization.product Time μ J g (t,x)) F] with ω hsω hrω hmul
  have hscalar : HilbertFieldRealization.product Time μ J g (t,x) =
      (J (h (t : ℝ))) x :=
    hgx.trans (congrArg (fun v : H ↦ J v x) hbt)
  change (HilbertFieldRealization.product Time μ J g (t,x) • F) ω = _ at hmul
  have hswap : F ω • J (h (t : ℝ)) x =
      HilbertFieldRealization.product Time μ J g (t,x) * F ω := by
    rw [hscalar]
    exact mul_comm _ _
  exact hsω.trans (hrω.trans (hswap.trans hmul.symm))

omit [P.IsComplete] in
/-- A bounded scalar sample map acts on a realized pure row by acting on its sample factor. -/
theorem operator_row (L : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P) (h : 𝓣) (F : Lp ℝ 2 P) :
    letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    L.compLpL 2 ((Time).prod μ) (R ((Θ).symm (PAM.ScalarTensorLp.row P h F))) =
      R ((Θ).symm (PAM.ScalarTensorLp.row P h (L F))) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  apply Lp.ext
  filter_upwards [L.coeFn_compLpL (R ((Θ).symm (PAM.ScalarTensorLp.row P h F))),
    read_row μ J D h F, read_row μ J D h (L F)] with q hL hF hLF
  exact hL.trans ((congrArg L hF).trans ((L.map_smul _ _).trans hLF.symm))

local instance noiseSigma_fact : Fact (GivenNoiseSigma.sourceSigma D ≤ ‹MeasurableSpace Ω›) :=
  ⟨GivenNoiseSigma.sourceSigma_le D⟩

/-- Actual vector projection and physical sample projection commute with the original reader. -/
theorem operator_source (n : ℕ) (F : WienerVectorNoise.Space D) :
    letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    (ScalarChaosProjection.projection D basis n).compLpL 2 ((Time).prod μ) (R ((Θ).symm F.val)) =
      R ((Θ).symm (VectorChaosProjection.projection D basis n F).val) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let T := (R).toContinuousLinearMap.comp (Θ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let L := (ScalarChaosProjection.projection D basis n).compLpL 2 ((Time).prod μ)
  let S := (WienerVectorNoise.Space D).subtypeL
  change (L.comp (T.comp S)) F = (T.comp (S.comp (VectorChaosProjection.projection D basis n))) F
  apply VectorChaosProjection.eq_of_tensor_rows (WienerVectorNoise.realization D) _ _ _ F
  intro h G
  change L (T (VectorChaosProjection.row D h G).val) =
    T (VectorChaosProjection.projection D basis n (VectorChaosProjection.row D h G)).val
  rw [VectorChaosProjection.row_ambient, VectorChaosProjection.projection_row,
    VectorChaosProjection.row_ambient]
  exact (operator_row μ J D _ h G.val).trans
    (congrArg (fun v ↦ T (PAM.ScalarTensorLp.row P h v))
      (ScalarChaosProjection.projection_noise D basis n G))

/-- The original predictable input and its actual vector projection agree under
the same canonical physical reader, prior to any identification of the
projected pointwise integrand. -/
theorem operator_target (n : ℕ) (u : GivenChronologicalCreation.Target D) :
    letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    let F : WienerVectorNoise.Space D := ⟨ChronologicalDivergenceSeries.reading D u,
      PredictableVectorNoise.reading_mem D basis u⟩
    (ScalarChaosProjection.projection D basis n).compLpL 2 ((Time).prod μ) (R u.val) =
      R ((Θ).symm (VectorChaosProjection.projection D basis n F).val) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let F : WienerVectorNoise.Space D := ⟨ChronologicalDivergenceSeries.reading D u,
    PredictableVectorNoise.reading_mem D basis u⟩
  have hu : (Θ).symm F.val = u.val := (Θ).symm_apply_apply u.val
  simpa only [hu] using operator_source μ J D basis n F

end BCCK.SpatialChaosProjection
