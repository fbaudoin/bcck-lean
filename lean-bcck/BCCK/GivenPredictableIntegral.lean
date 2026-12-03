module

public import BCCK.IsonormalFiltration
public import PAM.ContinuousIntegralVersion
public import PAM.TensorCompletion

/-! # Continuous predictable integrals on the given original probability space

The same Hilbert coefficients are transported isometrically into the generic
covariance presentation. Its constructed continuous integral is a martingale
on the actual all-test source filtration, with the original coefficient energy.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.GivenPredictableIntegral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => D.indexedNoise
local notation "E" => HilbertNoisePresentation.equivalence basis

variable (ψ : ℝ≥0 × Ω → H)
  (hψ : StronglyMeasurable[D.filtration.predictable] ψ)
  (hLp : MemLp ψ 2 (PAM.HilbertStepEnergy.timeMeasure.prod P))

/-- Actual pointwise isometric transport of the original coefficient class. -/
def rawClass : Lp (PAM.SpatialCovarianceHilbert.Hilbert (PAM.SpatialCovarianceHilbert.ofGraphNoise G N))
    2 (PAM.HilbertStepEnergy.timeMeasure.prod P) :=
  PAM.TensorCompletion.mapLp (PAM.HilbertStepEnergy.timeMeasure.prod P) (E).symm.toLinearIsometry
    (hLp.toLp ψ)

omit [P.IsComplete] in
/-- The transported class has the literal inverse-isometry representative of the same original coefficients. -/
theorem rawClass_ae : rawClass D basis ψ hLp =ᵐ[PAM.HilbertStepEnergy.timeMeasure.prod P]
    (fun q ↦ (E).symm (ψ q)) :=
  (PAM.TensorCompletion.mapLp_ae_eq (PAM.HilbertStepEnergy.timeMeasure.prod P)
    (E).symm.toLinearIsometry (hLp.toLp ψ)).trans ((hLp.coeFn_toLp).fun_comp (E).symm)

include hψ in
/-- Actual source predictability passes through the derived equality of the original filtrations. -/
theorem predictable_rawClass : AEStronglyMeasurable[
    (PAM.SpatialNoiseFiltration.completedNatural D.indexedNoise.W D.indexedNoise.measurable P).predictable]
      (rawClass D basis ψ hLp) (PAM.HilbertStepEnergy.timeMeasure.prod P) := by
  have hm : StronglyMeasurable[D.filtration.predictable] (fun q ↦ (E).symm (ψ q)) :=
    (E).symm.continuous.comp_stronglyMeasurable hψ
  rw [IsonormalFiltration.filtration_eq D basis] at hm
  exact hm.aestronglyMeasurable.congr (rawClass_ae D basis ψ hLp).symm

/-- The actual conventional predictable class on the unchanged original Ω/P. -/
def integrand : PAM.ElementaryPredictableLp.Target G N :=
  ⟨rawClass D basis ψ hLp,
    mem_lpMeas_iff_aestronglyMeasurable.mpr (predictable_rawClass D basis ψ hψ hLp)⟩

/-- The actual generic continuous integral, without probability-space transfer. -/
def process : ℝ≥0 → Ω → ℝ :=
  PAM.ContinuousIntegralVersion.process G N (integrand D basis ψ hψ hLp)

/-- Every selected original sample path is continuous. -/
theorem continuous_process (ω : Ω) : Continuous (fun t ↦ process D basis ψ hψ hLp t ω) :=
  PAM.ContinuousIntegralVersion.continuous_path G N _ ω

/-- Joint time/sample measurability holds on the original product space. -/
theorem measurable_process : Measurable (Function.uncurry (process D basis ψ hψ hLp)) :=
  PAM.ContinuousIntegralVersion.measurable_process G N _

/-- The actual continuous integral is a martingale on the source ALL-test completed past. -/
theorem martingale_process : Martingale (process D basis ψ hψ hLp) D.filtration P := by
  rw [IsonormalFiltration.filtration_eq D basis]
  exact PAM.ContinuousIntegralVersion.martingale_process G N _

/-- Exact Ito energy uses the original H coefficients on the original probability space. -/
theorem process_energy (t : ℝ≥0) :
    (∫ ω, process D basis ψ hψ hLp t ω ^ 2 ∂P) =
      ∫ s in Ioc 0 t, (∫ ω, ‖ψ (s,ω)‖ ^ 2 ∂P) ∂PAM.HilbertStepEnergy.timeMeasure := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have he := PAM.ContinuousIntegralVersion.process_ito_isometry G N (integrand D basis ψ hψ hLp) t
  refine he.trans ?_
  apply integral_congr_ae
  have hs := Measure.ae_ae_of_ae_prod (rawClass_ae D basis ψ hLp)
  filter_upwards [hs.filter_mono (ae_mono Measure.restrict_le_self)] with s hs
  apply integral_congr_ae
  filter_upwards [hs] with ω hω
  change ‖rawClass D basis ψ hLp (s,ω)‖ ^ 2 = ‖ψ (s,ω)‖ ^ 2
  rw [hω]
  exact congrArg (fun r : ℝ ↦ r ^ 2) ((E).symm.norm_map (ψ (s,ω)))

end BCCK.GivenPredictableIntegral
