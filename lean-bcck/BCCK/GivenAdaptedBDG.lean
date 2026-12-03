module
public import BCCK.GivenPredictableBDG
public import BCCK.GivenAdaptedPathBracket

/-! # The source BDG estimate for original adapted integrands at one real time horizon

The actual adapted representative has the same pathwise bracket on the original
real-time measure. The estimate needs no future adaptation or energy hypotheses.
Its constant is order-only, including at the white-noise endpoint.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace BCCK.GivenAdaptedBDG

open PAM.HilbertStepEnergy (timeMeasure)
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
  (u : ℝ≥0 → Ω → H) (T : ℝ≥0)
  (hu : StronglyMeasurable (fun q : ℝ × Ω ↦ u q.1.toNNReal q.2))
  (ha : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
    AEStronglyMeasurable[D.filtration r.toNNReal] (u r.toNNReal) P)
  (hT : MemLp (fun q : ℝ × Ω ↦ u q.1.toNNReal q.2) 2
    ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod P))

/-- The literal source pathwise bracket on the original real time and sample space. -/
def bracket (u : ℝ≥0 → Ω → H) (T : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ t in Ioc (0 : ℝ) (T : ℝ), ‖u t.toNNReal ω‖^2

local notation "U" => GivenFiniteAdaptedIntegral.cutoff u T
local notation "SM" => GivenFiniteAdaptedIntegral.stronglyMeasurable_cutoff u T hu
local notation "AD" => GivenFiniteAdaptedIntegral.adapted_cutoff D u T ha
local notation "LP" => GivenFiniteAdaptedIntegral.memLp_cutoff D u T hT
local notation "ψ" => Function.uncurry (GivenAdaptedIntegral.representative D U)
local notation "hψ" => GivenAdaptedIntegral.stronglyPredictable_representative D U SM AD LP
local notation "hΨ" => GivenAdaptedIntegral.memLp_representative D U SM AD LP
local notation "V" => GivenFiniteAdaptedIntegral.process D basis u T hu ha hT T
local notation "C" => GivenGridBracket.constant

/-- The original finite-valued source inequality, with genuine absolute-moment integrability. -/
theorem moment_le (p : ℝ) (hp : 2 ≤ p)
    (hb : Integrable (fun ω ↦ (bracket u T ω)^(p/2)) P) :
    Integrable (fun ω ↦ |V ω|^p) P ∧
      (∫ ω, |V ω|^p ∂P) ≤ C p * ∫ ω, (bracket u T ω)^(p/2) ∂P := by
  have h := GivenAdaptedPathBracket.bracket_ae D u T hu ha hT
  have he : (fun ω ↦ (GivenBracketConvergence.bracket T ψ ω)^(p/2)) =ᵐ[P]
      (fun ω ↦ (bracket u T ω)^(p/2)) := h.fun_comp (fun a : ℝ ↦ a^(p/2))
  have hm := GivenPredictableBDG.moment_le D basis T p hp ψ hψ hΨ (hb.congr he.symm)
  refine ⟨hm.1,?_⟩
  rw [← integral_congr_ae he]
  exact hm.2

/-- The source BDG estimate in nonnegative extended expectation allows infinite bracket moments. -/
theorem lintegral_le (p : ℝ) (hp : 2 ≤ p) :
    (∫⁻ ω, ENNReal.ofReal (|V ω|^p) ∂P) ≤ ENNReal.ofReal (C p) *
      ∫⁻ ω, ENNReal.ofReal ((bracket u T ω)^(p/2)) ∂P := by
  have h := GivenAdaptedPathBracket.bracket_ae D u T hu ha hT
  have he : (fun ω ↦ ENNReal.ofReal ((GivenBracketConvergence.bracket T ψ ω)^(p/2))) =ᵐ[P]
      (fun ω ↦ ENNReal.ofReal ((bracket u T ω)^(p/2))) := h.fun_comp
        (fun a : ℝ ↦ ENNReal.ofReal (a^(p/2)))
  rw [← lintegral_congr_ae he]
  exact GivenPredictableBDG.lintegral_le D basis T p hp ψ hψ hΨ

end BCCK.GivenAdaptedBDG
