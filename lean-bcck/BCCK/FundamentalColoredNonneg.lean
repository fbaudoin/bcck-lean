module
public import BCCK.CountableIntegralNonneg
public import BCCK.ColoredInitialRepresentation
public import BCCK.RieszWickNonneg
/-! # Original colored endpoint rows are nonnegative almost surely

For a fixed positive time and starting point, the same chosen original endpoint
field is spatially nonnegative almost everywhere on one probability-full event.
The proof uses actual indicator-data solution positivity and the genuine spatial
representation. It does not assert fixed endpoint-pair positivity, composition,
or a universal event for all observation parameters.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace BCCK.FundamentalColoredNonneg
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
local notation "ub" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "Z" => FundamentalColoredJoint.field μ p heat β r dw c C
  hdw hc hC γ hγ h2γr hD hl hu D basis

include s hB hp hlaw hadapt hsmp hβ in
/-- The source rowwise nonnegativity step, with the original path-law inputs retained. -/
theorem row_ae_nonneg (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X)
    (hstart : ∀ᵐ ω ∂Q x, B 0 ω = x) :
    ∀ᵐ ω ∂P, ∀ᵐ y ∂μ, 0 ≤ Z (⟨((T : ℝ),(x,y)),hT⟩,ω) := by
  have hOne : MemLp (fun _ : X ↦ (1 : ℝ)) ∞ μ := memLp_top_const 1
  have hRepOne := ColoredInitialRepresentation.field_representation μ p heat β r dw c C
    hdw hc hC γ hγ h2γr hD hl hu D basis (fun _ ↦ 1) measurable_const hOne T hT x
  apply CountableIntegralNonneg.ae_ae_nonneg μ P
    (fun ω y ↦ Z (⟨((T : ℝ),(x,y)),hT⟩,ω))
  · simpa only [one_mul] using hRepOne.1
  intro E hE
  let f : X → ℝ := E.indicator (fun _ ↦ 1)
  have hf : Measurable f := measurable_const.indicator hE
  have hb : MemLp f ∞ μ := hOne.indicator hE.nullMeasurableSet
  have hn : 0 ≤ᵐ[μ] f := Eventually.of_forall (fun y ↦ by
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)
  have hRep := ColoredInitialRepresentation.field_representation μ p heat β r dw c C
    hdw hc hC γ hγ h2γr hD hl hu D basis f hf hb T hT x
  have hPos := RieszWickNonneg.chaos_ae_nonneg μ p heat hp s r C hC.le ub γ hγ h2γr hD
    Q B hB hlaw ℱ hadapt hsmp f hf hb hn β hβ T hT x hstart D basis
  have hField := ColoredChaosJointField.field_ae μ p heat r C ub γ hγ h2γr hC.le hD
    f hf hb β D basis T hT x
  filter_upwards [hPos, hField, hRep.2] with ω hpos hfield hrep
  have hnint : 0 ≤ ∫ y, f y * Z (⟨((T : ℝ),(x,y)),hT⟩,ω) ∂μ := by
    rw [← hrep]
    rw [hfield]
    exact hpos
  have he : (fun y ↦ f y * Z (⟨((T : ℝ),(x,y)),hT⟩,ω)) =
      E.indicator (fun y ↦ Z (⟨((T : ℝ),(x,y)),hT⟩,ω)) := by
    funext y
    by_cases hy : y ∈ E <;> simp [f, hy]
  rw [he, integral_indicator hE] at hnint
  exact hnint
end BCCK.FundamentalColoredNonneg
