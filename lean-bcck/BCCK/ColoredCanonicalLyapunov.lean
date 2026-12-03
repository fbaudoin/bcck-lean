module
public import BCCK.ColoredLyapunovRate
public import BCCK.ColoredOriginalMomentIdentification

/-! # Real-order rates of the original canonical positive-order solutions -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter UniformSpace
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredCanonicalLyapunov
open FundamentalWhiteJoint ColoredNonnegativeKernel

variable {X A Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mA : MeasurableSpace A] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (Q : X → Measure A) [∀ x, IsProbabilityMeasure (Q x)]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (hcont : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ E : Set X, MeasurableSet E →
    (Q x).real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (ℱ : Filtration ℝ≥0 mA) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState Q ℱ B)
  (hstart : ∀ x, ∀ᵐ ω ∂Q x, B 0 ω = x)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hβ : 0 ≤ β)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))

variable (dh CV cv : ℝ) (hCV : 0 < CV) (hcv : 0 < cv)
  (hLower : ∀ x : X, ∀ R > 0, ENNReal.ofReal (cv*R^dh) ≤ μ (Metric.ball x R))
  (hUpper : ∀ x : X, ∀ R > 0, μ (Metric.ball x R) ≤ ENNReal.ofReal (CV*R^dh))

local notation "ub" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "W" => fun u₀ hu₀ hb ↦
  ColoredChaosJointField.field μ p heat r C ub γ hγ h2γr hC.le hD u₀ hu₀ hb β D basis

include s hB hcont hlaw hadapt hsmp hstart hβ hdw hl hCV hcv hLower hUpper in
/-- For every real order at least one, all original canonical positive-order fields
with nonzero nonnegative bounded data have one finite point-independent rate. -/
theorem exists_rate (o : X) (q : ℝ) (hq : 1 ≤ q) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ∀ (x : X) (u₀ : X → ℝ) (hu₀ : Measurable u₀) (hb : MemLp u₀ ⊤ μ),
      0 ≤ᵐ[μ] u₀ → ¬ u₀ =ᵐ[μ] 0 →
      Tendsto (fun t ↦ Real.log (∫ ω, W u₀ hu₀ hb ((t,x),ω)^q ∂P)/t) atTop (𝓝 ℓ) := by
  obtain ⟨ℓ,hℓ,h⟩ := ColoredLyapunovRate.exists_rate μ p heat s Q B hB hcont hlaw ℱ
    hadapt hsmp hstart β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis
    dh CV cv hCV hcv hLower hUpper o q hq
  refine ⟨ℓ,hℓ,fun x u₀ hu₀ hb h₀ hne ↦ (h x u₀ hu₀ hb h₀ hne).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [ColoredOriginalMomentIdentification.moment_eq μ p heat s Q B hB hcont hlaw ℱ
    hadapt hsmp hstart β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis
    u₀ hu₀ hb h₀ q hq t ht x]

end BCCK.ColoredCanonicalLyapunov
