module
public import BCCK.FundamentalColoredNonneg
public import BCCK.KernelProfileNonneg
public import BCCK.FundamentalColoredProfileLaw
/-! # Original colored endpoint columns are nonnegative almost surely

The actual Borel law of the spatial profile reverses endpoint selections. The
nonnegative closed cone of its arctangent L² code therefore transfers the
proved rowwise property to columns on the same original Ω/P. This is still an
almost-everywhere spatial statement at each fixed positive time and endpoint.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace BCCK.FundamentalColoredColumnNonneg
variable {X A Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mA : MeasurableSpace A] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (Q : X → Measure A) [∀ x, IsProbabilityMeasure (Q x)]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ E : Set X, MeasurableSet E →
    (Q x).real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (ℱ : Filtration ℝ≥0 mA) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState Q ℱ B)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hβ : 0 ≤ β)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))
local notation "Z" => FundamentalColoredJoint.field μ p heat β r dw c C
  hdw hc hC γ hγ h2γr hD hl hu D basis

include s hB hp hlaw hadapt hsmp hβ in
/-- The actual original column sign follows from profile reversal, without a supplied sign law. -/
theorem column_ae_nonneg (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X)
    (hstart : ∀ᵐ ω ∂Q x, B 0 ω = x) :
    ∀ᵐ ω ∂P, ∀ᵐ y ∂μ, 0 ≤ Z (⟨((T : ℝ),(y,x)),hT⟩,ω) := by
  let b : X → X × X := fun y ↦ (x,y)
  have hb : Measurable b := measurable_const.prodMk measurable_id
  let f := FundamentalColoredProfileLaw.endpoint μ p heat β r dw c C
    hdw hc hC γ hγ h2γr hD hl hu D basis b T hT
  let g := FundamentalColoredProfileLaw.endpoint μ p heat β r dw c C
    hdw hc hC γ hγ h2γr hD hl hu D basis (Prod.swap ∘ b) T hT
  have hf : Measurable f := FundamentalColoredProfileLaw.measurable_endpoint μ p heat
    β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b hb T hT
  have hg : Measurable g := FundamentalColoredProfileLaw.measurable_endpoint μ p heat
    β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis (Prod.swap ∘ b)
      (measurable_swap.comp hb) T hT
  have hLaw := FundamentalColoredProfileLaw.reversal μ p heat β r dw c C
    hdw hc hC γ hγ h2γr hD hl hu D basis μ b hb T hT
  have hRow : ∀ᵐ ω ∂P, 0 ≤ᵐ[μ] fun y ↦ f (y,ω) :=
    FundamentalColoredNonneg.row_ae_nonneg μ p heat s Q B hB hp hlaw ℱ hadapt hsmp
      β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis T hT x hstart
  exact KernelProfileNonneg.ae_nonneg_of_identDistrib μ f hf g hg P P hLaw hRow
end BCCK.FundamentalColoredColumnNonneg
