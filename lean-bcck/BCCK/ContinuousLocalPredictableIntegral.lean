module

public import BCCK.ContinuousPredictableIntegral
public import BCCK.LocallyPredictableIntegral

/-! # Continuous finite-horizon versions for genuinely local predictable data

Only the original finite-horizon L² hypothesis is used to construct a continuous
process. Its restriction agrees at each time with every compatible earlier
local integral. No global time energy is assumed.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.ContinuousLocalPredictableIntegral
open LocallyPredictableIntegral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- Actual continuous process for finite-horizon data, using genuine original zero extension. -/
def process (T : ℝ≥0) (ψ : ℝ≥0 × IsonormalConstruction.Sample ι → H)
    (hψ : MemLp (m0 := PredictableSigma.sigma basis) ψ 2
      ((PredictableSigma.measure basis).restrict (horizon T))) :
    ℝ≥0 → IsonormalConstruction.Sample ι → ℝ :=
  ContinuousPredictableIntegral.process basis (globalClass basis T ψ hψ)

/-- Every actual finite-horizon version has continuous paths at every sample. -/
theorem continuous_process (T : ℝ≥0) (ψ : ℝ≥0 × IsonormalConstruction.Sample ι → H)
    (hψ : MemLp (m0 := PredictableSigma.sigma basis) ψ 2
      ((PredictableSigma.measure basis).restrict (horizon T))) (ω : IsonormalConstruction.Sample ι) :
    Continuous (fun t ↦ process basis T ψ hψ t ω) :=
  ContinuousPredictableIntegral.continuous_process basis (globalClass basis T ψ hψ) ω

/-- The finite-horizon continuous version is genuinely jointly measurable. -/
theorem measurable_process (T : ℝ≥0) (ψ : ℝ≥0 × IsonormalConstruction.Sample ι → H)
    (hψ : MemLp (m0 := PredictableSigma.sigma basis) ψ 2
      ((PredictableSigma.measure basis).restrict (horizon T))) :
    Measurable (Function.uncurry (process basis T ψ hψ)) :=
  ContinuousPredictableIntegral.measurable_process basis (globalClass basis T ψ hψ)

/-- Exact fixed-time agreement with every earlier local integral, under its original measure. -/
theorem process_ae (T : ℝ≥0) (ψ : ℝ≥0 × IsonormalConstruction.Sample ι → H)
    (hψT : MemLp (m0 := PredictableSigma.sigma basis) ψ 2
      ((PredictableSigma.measure basis).restrict (horizon T))) (s : ℝ≥0) (hsT : s ≤ T)
    (hψs : MemLp (m0 := PredictableSigma.sigma basis) ψ 2
      ((PredictableSigma.measure basis).restrict (horizon s))) :
    process basis T ψ hψT s =ᵐ[IsonormalConstruction.law ι] value basis ψ s hψs := by
  have he := ContinuousPredictableIntegral.process_ae basis (globalClass basis T ψ hψT) s
  rw [global_value_eq_local basis ψ s T hsT hψs hψT] at he
  exact he

/-- Actual null augmentation preserves past adaptation of this very finite-horizon version. -/
theorem measurable_process_past (T : ℝ≥0) (ψ : ℝ≥0 × IsonormalConstruction.Sample ι → H)
    (hψ : MemLp (m0 := PredictableSigma.sigma basis) ψ 2
      ((PredictableSigma.measure basis).restrict (horizon T))) (s : ℝ≥0) :
    Measurable[TemporalNoise.filtration basis (s : ℝ)] (process basis T ψ hψ s) :=
  ContinuousPredictableIntegral.measurable_process_past basis (globalClass basis T ψ hψ) s

/-- The zero-extended finite-horizon version is a genuine martingale on the actual filtration. -/
theorem martingale_process (T : ℝ≥0) (ψ : ℝ≥0 × IsonormalConstruction.Sample ι → H)
    (hψ : MemLp (m0 := PredictableSigma.sigma basis) ψ 2
      ((PredictableSigma.measure basis).restrict (horizon T))) :
    Martingale (process basis T ψ hψ) (PredictableSigma.filtration basis) (IsonormalConstruction.law ι) :=
  ContinuousPredictableIntegral.martingale_process basis (globalClass basis T ψ hψ)

/-- Literal source expected time-integrated energy at every earlier horizon. -/
theorem process_energy (T : ℝ≥0) (ψ : ℝ≥0 × IsonormalConstruction.Sample ι → H)
    (hψT : MemLp (m0 := PredictableSigma.sigma basis) ψ 2
      ((PredictableSigma.measure basis).restrict (horizon T))) (s : ℝ≥0) (hsT : s ≤ T)
    (hψs : MemLp (m0 := PredictableSigma.sigma basis) ψ 2
      ((PredictableSigma.measure basis).restrict (horizon s))) :
    (∫ ω, process basis T ψ hψT s ω ^ 2 ∂IsonormalConstruction.law ι) =
      ∫ ω, (∫ r in Ioc (0 : ℝ) (s : ℝ), ‖ψ (r.toNNReal, ω)‖ ^ 2) ∂IsonormalConstruction.law ι :=
  (integral_congr_ae ((process_ae basis T ψ hψT s hsT hψs).fun_comp (fun z : ℝ ↦ z ^ 2))).trans
    (value_energy_expected basis ψ s hψs)

end BCCK.ContinuousLocalPredictableIntegral
