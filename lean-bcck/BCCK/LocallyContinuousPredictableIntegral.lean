module

public import BCCK.ContinuousLocalPredictableIntegral
public import PAM.ContinuousHorizonPatch

/-! # One actual continuous martingale for locally L² predictable fields

The per-integer-horizon versions agree on one proved common sample event.
Actual generic horizon patching constructs a single continuous process,
without imposing finite expected energy on the whole infinite time axis.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.LocallyContinuousPredictableIntegral
open LocallyPredictableIntegral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
variable (ψ : ℝ≥0 × IsonormalConstruction.Sample ι → H)
variable (hψ : ∀ t, MemLp (m0 := PredictableSigma.sigma basis) ψ 2
  ((PredictableSigma.measure basis).restrict (horizon t)))

/-- Genuine continuous original-data versions on each integer horizon. -/
def approximant (n : ℕ) : ℝ≥0 → IsonormalConstruction.Sample ι → ℝ :=
  ContinuousLocalPredictableIntegral.process basis n ψ (hψ n)

/-- Actual fixed-time compatibility on every integer overlap. -/
theorem approximant_compatible (n m : ℕ) (t : ℝ≥0) (htn : t ≤ n) (htm : t ≤ m) :
    approximant basis ψ hψ n t =ᵐ[IsonormalConstruction.law ι] approximant basis ψ hψ m t :=
  (ContinuousLocalPredictableIntegral.process_ae basis n ψ (hψ n) t htn (hψ t)).trans
    (ContinuousLocalPredictableIntegral.process_ae basis m ψ (hψ m) t htm (hψ t)).symm

/-- The actual repaired common continuous patch, built from the same original local data. -/
def process : ℝ≥0 → IsonormalConstruction.Sample ι → ℝ :=
  PAM.ContinuousHorizonPatch.process (approximant basis ψ hψ)

/-- The single patched process has actual continuous paths at every sample. -/
theorem continuous_process (ω : IsonormalConstruction.Sample ι) :
    Continuous (fun t ↦ process basis ψ hψ t ω) :=
  PAM.ContinuousHorizonPatch.continuous_path (approximant basis ψ hψ)
    (fun n ω ↦ ContinuousLocalPredictableIntegral.continuous_process basis n ψ (hψ n) ω) ω

/-- Joint measurability is retained by the actual common-event repair. -/
theorem measurable_process : Measurable (Function.uncurry (process basis ψ hψ)) :=
  PAM.ContinuousHorizonPatch.measurable_process (approximant basis ψ hψ)
    (fun n ↦ ContinuousLocalPredictableIntegral.measurable_process basis n ψ (hψ n))

/-- At every deterministic time, the patch is exactly the original local integral class. -/
theorem process_ae (t : ℝ≥0) :
    process basis ψ hψ t =ᵐ[IsonormalConstruction.law ι] value basis ψ t (hψ t) := by
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact (PAM.ContinuousHorizonPatch.process_ae_eq (approximant basis ψ hψ)
    (fun n ω ↦ ContinuousLocalPredictableIntegral.continuous_process basis n ψ (hψ n) ω)
    (approximant_compatible basis ψ hψ) n t hn).trans
      (ContinuousLocalPredictableIntegral.process_ae basis n ψ (hψ n) t hn (hψ t))

/-- One full-measure event controls all times of all integer horizon versions. -/
theorem ae_all_horizons : ∀ᵐ ω ∂IsonormalConstruction.law ι, ∀ n : ℕ, ∀ t : ℝ≥0,
    t ≤ n → process basis ψ hψ t ω = approximant basis ψ hψ n t ω :=
  PAM.ContinuousHorizonPatch.ae_all_eq_on_horizon (approximant basis ψ hψ)
    (fun n ω ↦ ContinuousLocalPredictableIntegral.continuous_process basis n ψ (hψ n) ω)
    (approximant_compatible basis ψ hψ)

/-- The same actual completed natural filtration controls every patched process section. -/
theorem measurable_process_past (t : ℝ≥0) :
    Measurable[TemporalNoise.filtration basis (t : ℝ)] (process basis ψ hψ t) :=
  CompletedPastMeasurability.measurable_of_ae_eq basis (t : ℝ)
    (LocallyPredictableIntegral.measurable_value basis ψ t (hψ t)) (process_ae basis ψ hψ t)

/-- The actual globally continuous local-data process is a genuine martingale. -/
theorem martingale_process :
    Martingale (process basis ψ hψ) (PredictableSigma.filtration basis) (IsonormalConstruction.law ι) :=
  (LocallyPredictableIntegral.martingale basis ψ hψ).congr
    (fun t ↦ (measurable_process_past basis ψ hψ t).stronglyMeasurable)
    (fun t ↦ (process_ae basis ψ hψ t).symm)

/-- Continuous adapted paths make this actual process strongly progressive. -/
theorem stronglyProgressive_process :
    IsStronglyProgressive (PredictableSigma.filtration basis) (process basis ψ hψ) := by
  have ha : StronglyAdapted (PredictableSigma.filtration basis) (process basis ψ hψ) :=
    fun t ↦ (measurable_process_past basis ψ hψ t).stronglyMeasurable
  exact ha.isStronglyProgressive_of_continuous (continuous_process basis ψ hψ)

/-- Actual square integrability holds separately at every finite time. -/
theorem memLp_process (t : ℝ≥0) : MemLp (process basis ψ hψ t) 2 (IsonormalConstruction.law ι) :=
  (memLp_congr_ae (process_ae basis ψ hψ t)).mpr (Lp.memLp _)

/-- Exact original finite-time expectation-of-energy identity for the continuous process. -/
theorem process_energy (t : ℝ≥0) :
    (∫ ω, process basis ψ hψ t ω ^ 2 ∂IsonormalConstruction.law ι) =
      ∫ ω, (∫ r in Ioc (0 : ℝ) (t : ℝ), ‖ψ (r.toNNReal, ω)‖ ^ 2) ∂IsonormalConstruction.law ι :=
  (integral_congr_ae ((process_ae basis ψ hψ t).fun_comp (fun z : ℝ ↦ z ^ 2))).trans
    (value_energy_expected basis ψ t (hψ t))

end BCCK.LocallyContinuousPredictableIntegral
