module
public import BCCK.PositiveIntegralMoment
public import BCCK.ColoredNonnegativeKernel

/-! # Exact original colored kernel and profile moment smoothing -/

@[expose] public section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.ColoredKernelMoment
open FundamentalWhiteJoint ColoredNonnegativeKernel

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))

local notation "K" => ColoredNonnegativeKernel.kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "Z" => FundamentalColoredInterval.field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "σ" => HeatProfileDilation.scale (1/(dw-1)) (c/2) C

/-- The original colored kernel has the source spatially localized real-order moment bound. -/
theorem kernel_moment (q : ℝ) (hq : 1 ≤ q) :
    ∃ A E : ℝ, 0 < A ∧ 0 < E ∧
      ∀ (a t : ℝ) (ha : 0 ≤ a) (hat : a < t) (x y : X),
        (∫⁻ ω, K a t ha hat ((x,y),ω) ^ q ∂P) ≤
          ENNReal.ofReal (A*Real.exp (E*(t-a))*p (σ*(t-a)) x y) ^ q := by
  obtain ⟨A,E,hA,hE,h⟩ := FundamentalColoredInterval.moment μ p heat β r dw c C
    hdw hc hC γ hγ h2γr hD hl hu D basis q hq
  refine ⟨A,E,hA,hE,?_⟩
  intro a t ha hat x y
  let b : Parameter X := ⟨(t-a,(x,y)),sub_pos.mpr hat⟩
  let g : Ω → ℝ := fun ω ↦ Z a ha (b,ω)
  have hg := (h a ha b).1
  have hn : lpNorm (fun ω ↦ |g ω|) (ENNReal.ofReal q) P = lpNorm g (ENNReal.ofReal q) P := by
    change (eLpNorm (fun ω ↦ ‖g ω‖) (ENNReal.ofReal q) P).toReal = _
    rw [← toReal_eLpNorm (f := g), eLpNorm_norm g hg.aestronglyMeasurable]
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal |g ω| ^ q ∂P := by
      apply lintegral_mono
      intro ω
      apply ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (zero_le_one.trans hq)
      exact max_le (abs_nonneg _) (le_abs_self _)
    _ ≤ _ := PositiveIntegralMoment.ofReal_moment_le P q (zero_lt_one.trans_le hq) _
      hg.norm (ae_of_all _ (fun _ ↦ abs_nonneg _)) _ (hn.trans_le (h a ha b).2)

/-- Colored stochastic averaging has the exact dilated heat smoothing bound,
including all nonnegative profiles and infinite right-hand sides. -/
theorem profile_moment (q : ℝ) (hq : 1 ≤ q) :
    ∃ A E : ℝ, 0 < A ∧ 0 < E ∧
      ∀ (a t : ℝ) (ha : 0 ≤ a) (hat : a < t) (x : X)
        (f : X → ℝ≥0∞) (_ : Measurable f),
        (∫⁻ ω, NonnegativeKernelOperator.apply μ (K a t ha hat) f (x,ω) ^ q ∂P) ≤
          (ENNReal.ofReal (A*Real.exp (E*(t-a))) *
            (∫⁻ y, ENNReal.ofReal (p (σ*(t-a)) x y) * f y ∂μ)) ^ q := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  obtain ⟨A,E,hA,hE,h⟩ := kernel_moment μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis q hq
  refine ⟨A,E,hA,hE,?_⟩
  intro a t ha hat x f hf
  let k := A*Real.exp (E*(t-a))
  let τ := σ*(t-a)
  have hk : 0 < k := mul_pos hA (Real.exp_pos _)
  have hτ : 0 < τ := mul_pos (HeatProfileDilation.scale_pos (1/(dw-1)) (c/2) C (by positivity) hC)
    (sub_pos.mpr hat)
  have hm : Measurable (fun y ↦ p τ x y) :=
    heat.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  let H : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (k*p τ x y)
  have hH : Measurable H := (measurable_const.mul hm).ennreal_ofReal
  have hp0 (y : X) : 0 < p τ x y :=
    (mul_pos (mul_pos hc (Real.rpow_pos_of_pos hτ _)) (Real.exp_pos _)).trans_le (hl τ hτ x y)
  have hpH (y : X) : H y ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (mul_pos hk (hp0 y))
  have hs := PositiveIntegralMoment.kernel_moment μ P q hq (K a t ha hat)
    (measurable_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis a t ha hat) x
    H f hH hf hpH (fun _ ↦ ENNReal.ofReal_ne_top) (h a t ha hat x)
  have he : (∫⁻ y, H y * f y ∂μ) =
      ENNReal.ofReal k * ∫⁻ y, ENNReal.ofReal (p τ x y) * f y ∂μ := by
    have hM := hm.ennreal_ofReal.mul hf
    simp only [H,ENNReal.ofReal_mul hk.le,mul_assoc]
    exact lintegral_const_mul _ hM
  rwa [he] at hs

end BCCK.ColoredKernelMoment
