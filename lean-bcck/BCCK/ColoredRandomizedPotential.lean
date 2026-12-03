module
public import BCCK.ColoredRandomizedPrior
public import BCCK.ColoredWeightedCoefficient
/-!
# Literal signed potential of each original randomized colored row

The already-constructed original scalar row image retains its literal spatial
potential against the jointly measurable source chaos coefficient. Integrability
and the sample-a.e. scalar representative follow from actual L²(P) Bochner
integrability on the original probability space.
-/
@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
namespace BCCK.ColoredRandomizedPotential
open scoped TensorProduct
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2 * γ < r) (hC : 0 ≤ C)
  (hD : 0 < 1 + 2 * γ - r)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable)))





include k in
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [SigmaFinite μ] in
private theorem measurable_weight (t : ℝ) (x z : X) :
    Measurable (ColoredHeatPriorPotential.spatialWeight p γ β t x z) := by
  exact ((RieszKernel.measurable γ p k.measurable).ennreal_toReal.comp
    (measurable_const.prodMk measurable_id)).mul
    (measurable_const.mul (k.measurable.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))))

set_option maxHeartbeats 800000 in
/-- The actual row image is the literal signed Green potential of βp times the
original jointly measurable nth chaos coefficient, including n=0. -/
abbrev source_physical_inside (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :=
  (ColoredRandomizedPrior.source_inside μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis
    n T hT x).mono
    (q := fun s ↦ ∀ hsp : 0 < s, ∀ _ : s < T, ∀ᵐ z ∂μ,
      (fun ω ↦ ColoredRandomizedPrior.source_image μ p k r C hu γ hγ hγr hC hD
        u₀ h₀ hb β D basis n T hT x s (z,ω)) =ᵐ[P]
      (fun ω ↦ ∫ y, ColoredHeatPriorPotential.spatialWeight p γ β (T-s) x z y *
        ColoredChaosJointField.termField μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n
          ((⟨(s,y),hsp⟩ : ColoredChaosJointField.Parameter X),ω) ∂μ))
    (fun s hs (hsp : 0 < s) (hst : s < T) ↦ by
      have h := hs hsp hst
      filter_upwards [h] with z hz
      have hm := measurable_weight μ p k γ β (T-s) x z
      have hw := ColoredHeatPriorPotential.integrable_spatialWeight μ p k r C hu
        γ hγ hγr hC β (T-s) (sub_pos.mpr hst) x z
      have hr := ColoredWeightedCoefficient.weighted_coefficient_integral_ae
        μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis s hsp n
        (ColoredHeatPriorPotential.spatialWeight p γ β (T-s) x z) hm hw
      exact hz.trans hr)

end BCCK.ColoredRandomizedPotential
