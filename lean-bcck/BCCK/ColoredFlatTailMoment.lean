module
public import BCCK.HeatLinearTail
public import BCCK.ColoredKernelMoment

/-! # Exponential flat-data tail for the actual original colored operator -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter UniformSpace
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredFlatTailMoment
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

local notation "K" => ColoredNonnegativeKernel.kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "Z" => FundamentalColoredInterval.field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "σ" => HeatProfileDilation.scale (1/(dw-1)) (c/2) C


local notation "Aug" => fun a t ↦ PAM.IndependenceCompletion.augment (D.supportedSigma (Ioo a t)) P


local notation "U" => fun a t ha ht f ↦ NonnegativeKernelOperator.apply μ (K a t ha ht) f

/-- The genuine original flat input outside the source linearly growing ball. -/
def exterior (o : X) (R t : ℝ) : X → ℝ≥0∞ :=
  (Metric.ball o (R*t))ᶜ.indicator (fun _ ↦ 1)

omit [SecondCountableTopology X] in
theorem measurable_exterior (o : X) (R t : ℝ) : Measurable (exterior o R t) :=
  measurable_const.indicator measurableSet_ball.compl

/-- The original exterior flat-data moment has the source exponentially small bound. -/
theorem exists_tail (q : ℝ) (hq : 1 ≤ q) :
    ∃ R A : ℝ, 0 < R ∧ 0 < A ∧ ∀ (t : ℝ) (ht : 0 < t) (o : X),
      (∫⁻ ω, U 0 t le_rfl ht (exterior o R t) (o,ω) ^ q ∂P) ≤
        ENNReal.ofReal (A*Real.exp (-t))^q := by
  obtain ⟨A,E,hA,hE,hBound⟩ := ColoredKernelMoment.profile_moment μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis q hq
  have hσ : 0 < σ := HeatProfileDilation.scale_pos (1/(dw-1)) (c/2) C (by positivity) hC
  obtain ⟨R,hR,T,hTpos,hT⟩ := HeatLinearTail.exists_tail μ p r dw c C hdw hc hC hl hu
    heat.mass σ hσ (E+1)
  refine ⟨R,A*T,hR,mul_pos hA hTpos,?_⟩
  intro t ht o
  have h := hBound 0 t le_rfl ht o (exterior o R t) (measurable_exterior o R t)
  rw [sub_zero] at h
  have hCut : (∫⁻ y, ENNReal.ofReal (p (σ*t) o y)*exterior o R t y ∂μ) =
      ∫⁻ y in (Metric.ball o (R*t))ᶜ, ENNReal.ofReal (p (σ*t) o y) ∂μ := by
    rw [← lintegral_indicator measurableSet_ball.compl]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ (Metric.ball o (R*t))ᶜ
    · rw [exterior,Set.indicator_of_mem hy,Set.indicator_of_mem hy,mul_one]
    · rw [exterior,Set.indicator_of_notMem hy,Set.indicator_of_notMem hy,mul_zero]
  rw [hCut] at h
  refine h.trans ((ENNReal.rpow_le_rpow
    (mul_le_mul' le_rfl (hT t ht o)) (zero_le_one.trans hq)).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (mul_pos hA (Real.exp_pos _)).le]
  congr 2
  calc
    _ = (A*T)*(Real.exp (E*t)*Real.exp (-(E+1)*t)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

end BCCK.ColoredFlatTailMoment
