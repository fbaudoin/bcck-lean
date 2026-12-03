module
public import BCCK.ColoredProfileMoments
public import BCCK.RieszWickNonneg
public import BCCK.ColoredKernelRepresentation

/-! # The original colored solution has the actual real positive operator moments -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter UniformSpace
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredOriginalMomentIdentification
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



variable (u₀ : X → ℝ) (hu₀ : Measurable u₀) (hb : MemLp u₀ ⊤ μ) (h₀ : 0 ≤ᵐ[μ] u₀)
local notation "ub" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "W" => ColoredChaosJointField.field μ p heat r C ub γ hγ h2γr hC.le hD
  u₀ hu₀ hb β D basis
local notation "M" => ColoredProfileMoments.moment μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis

include s hB hcont hlaw hadapt hsmp hstart hβ h₀ in
/-- Exact original Bochner moments of the canonical positive-order solution. -/
theorem moment_eq (q : ℝ) (hq : 1 ≤ q) (t : ℝ) (ht : 0 < t) (x : X) :
    (M x (fun y ↦ ENNReal.ofReal (u₀ y)) q t).toReal = ∫ ω, W ((t,x),ω)^q ∂P := by
  let T : ℝ≥0 := ⟨t,ht.le⟩
  have hn := RieszWickNonneg.chaos_ae_nonneg μ p heat hcont s r C hC.le ub γ hγ h2γr hD
    Q B hB hlaw ℱ hadapt hsmp u₀ hu₀ hb h₀ β hβ T ht x (hstart x) D basis
  have hf := ColoredChaosJointField.field_ae μ p heat r C ub γ hγ h2γr hC.le hD
    u₀ hu₀ hb β D basis t ht x
  have hPos : ∀ᵐ ω ∂P, 0 ≤ W ((t,x),ω) := by
    filter_upwards [hn,hf] with ω h₁ h₂
    exact h₂ ▸ h₁
  have hRep := ColoredKernelRepresentation.initial μ p heat s Q B hB hcont hlaw ℱ hadapt hsmp
    hstart β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis t ht x u₀ hu₀ hb h₀
  let g (ω : Ω) := ENNReal.ofReal (W ((t,x),ω))^q
  have hW := ColoredChaosJointField.measurable_field μ p heat r C ub γ hγ h2γr hC.le hD
    u₀ hu₀ hb β D basis
  have hg : Measurable g := ((hW.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal).pow_const _
  have hFin : ∀ᵐ ω ∂P, g ω < ⊤ :=
    ae_of_all P (fun _ ↦ (ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hq) ENNReal.ofReal_ne_top).lt_top)
  rw [ColoredProfileMoments.moment_of_pos μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
    x (fun y ↦ ENNReal.ofReal (u₀ y)) q t ht,lintegral_congr_ae (hRep.mono (fun _ h ↦ congrArg (· ^ q) h))]
  change (∫⁻ ω, g ω ∂P).toReal = _
  rw [← integral_toReal hg.aemeasurable hFin]
  apply integral_congr_ae
  filter_upwards [hPos] with ω hω
  dsimp only [g]
  rw [← ENNReal.toReal_rpow,ENNReal.toReal_ofReal hω]
end BCCK.ColoredOriginalMomentIdentification
