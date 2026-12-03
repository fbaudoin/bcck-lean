module

public import BCCK.GivenWickPathFormula
public import BCCK.RieszRegularizedWick

/-! # Wick Feynman–Kac representatives for the original white and colored noises -/

@[expose] public section
open MeasureTheory
open scoped ENNReal NNReal
noncomputable section

namespace BCCK.WhiteRegularizedWick

variable {X A Ω : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (ν : Measure A) [IsProbabilityMeasure ν]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (r C : ℝ) (hC : 0 ≤ C) (hu : ∀ s > 0, ∀ x, p s x x ≤ C * s ^ (-r))
  (T : ℝ≥0) (hT : 0 < (T : ℝ)) (ε : ℝ) (hε : 0 < ε) (x : X)
  (hlaw : ∀ E : Set X, MeasurableSet E →
    ν.real (B T ⁻¹' E) = ∫ y in E, p T x y ∂μ)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)
  {P : Measure Ω} (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P) (β : ℝ)

local notation "v" => WhiteSmoothedPath.direction μ p k.measurable k.symmetric k.chapman
  B hB r C hC hu (T : ℝ) ε hT hε
local notation "M" => Real.sqrt ((T : ℝ) * (C * 2 ^ (-r) * ε ^ (-r)))

include hlaw h₀ hb in
/-- The actual white Wick class has the scalar path expectation with variance subtraction. -/
theorem value_ae_pathIntegral [IsSeparable (TemporalNoise.timeMeasure.prod μ)] :
    ∃ Z : A × Ω → ℝ, Measurable Z ∧
      (∀ a, (fun ω ↦ Z (a,ω)) =ᵐ[P] D.W (v a)) ∧
      (∀ᵐ ω ∂P,
        let g := fun a ↦ u₀ (B T a) * Real.exp (β * Z (a,ω) - β ^ 2 * ‖v a‖ ^ 2 / 2)
        Integrable g ν ∧ value μ p k ν B hB r C hC hu T hT ε hε u₀ D β ω = ∫ a, g a ∂ν) := by
  have hv := WhiteSmoothedPath.stronglyMeasurable_direction μ p k.measurable
    k.symmetric k.chapman B hB r C hC hu T ε hT hε
  exact ⟨GivenWickPathFormula.observation D v hv, GivenWickPathFormula.measurable_observation D v hv,
    GivenWickPathFormula.observation_ae D v hv,
    GivenWickPathFormula.average_ae D v hv ν (u₀ ∘ B T)
      (h₀.comp (hB.comp (measurable_const.prodMk measurable_id)))
      (memLp_initial μ p k ν B hB T hT x hlaw u₀ h₀ hb)
      M (WhiteSmoothedPath.norm_direction_le μ p k.measurable k.symmetric k.chapman
        B hB r C hC hu T ε hT hε) β⟩

end BCCK.WhiteRegularizedWick

namespace BCCK.RieszRegularizedWick

variable {X A Ω : Type*} [MeasurableSpace X] [TopologicalSpace X] [FirstCountableTopology X]
  [SecondCountableTopology X] [BorelSpace X] [MeasurableSpace A] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (hp : Continuous (fun q : {t : ℝ // 0 < t} × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (ν : Measure A) [IsProbabilityMeasure ν]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (r C : ℝ) (hC : 0 ≤ C) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2 * γ < r)
  (T : ℝ≥0) (hT : 0 < (T : ℝ)) (ε : ℝ) (hε : 0 < ε) (x : X)
  (hlaw : ∀ E : Set X, MeasurableSet E →
    ν.real (B T ⁻¹' E) = ∫ y in E, p T x y ∂μ)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)
  {P : Measure Ω} (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω P)

local notation "v" => RieszSmoothedPath.direction μ p k hp r C hC hu γ hγ hγr B hB T ε hε
local notation "M" => Real.sqrt ((T : ℝ) *
  (C * Real.Gamma (r - 2 * γ) / Real.Gamma r * (2 * ε) ^ (2 * γ - r)))

include hT hlaw h₀ hb in
/-- The actual colored Wick class has the scalar path expectation with variance subtraction. -/
theorem value_ae_pathIntegral [IsSeparable (TemporalNoise.timeMeasure.prod μ)] :
    ∃ Z : A × Ω → ℝ, Measurable Z ∧
      (∀ a, (fun ω ↦ Z (a,ω)) =ᵐ[P] D.W (v a)) ∧
      (∀ᵐ ω ∂P,
        let g := fun a ↦ u₀ (B T a) * Real.exp (β * Z (a,ω) - β ^ 2 * ‖v a‖ ^ 2 / 2)
        Integrable g ν ∧ value μ p k hp ν B hB r C hC hu γ hγ hγr T ε hε u₀ β D ω = ∫ a, g a ∂ν) := by
  have hv := RieszSmoothedPath.stronglyMeasurable_direction μ p k hp r C hC hu γ hγ hγr
    B hB T ε hε
  exact ⟨GivenWickPathFormula.observation D v hv, GivenWickPathFormula.measurable_observation D v hv,
    GivenWickPathFormula.observation_ae D v hv,
    GivenWickPathFormula.average_ae D v hv ν (u₀ ∘ B T)
      (h₀.comp (hB.comp (measurable_const.prodMk measurable_id)))
      (WhiteRegularizedWick.memLp_initial μ p k ν B hB T hT x hlaw u₀ h₀ hb)
      M (RieszSmoothedPath.norm_direction_le μ p k hp r C hC hu γ hγ hγr
        B hB T ε hT hε) β⟩

end BCCK.RieszRegularizedWick
