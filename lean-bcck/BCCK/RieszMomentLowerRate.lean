module
public import BCCK.RieszFiniteBallLower
public import BCCK.BallTestingOptimization
public import BCCK.MomentRateFromNorm

/-! # Exact positive-order lower scaling for actual flat-field moment rates -/

@[expose] public section
open MeasureTheory Set ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.RieszMomentLowerRate

variable {X A Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mA : MeasurableSpace A] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (P : X → Measure A) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ E : Set X, MeasurableSet E →
    (P x).real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (ℱ : Filtration ℝ≥0 mA) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (hc : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun t ↦ B t ω))
  (hstart : ∀ x, ∀ᵐ ω ∂P x, B 0 ω = x)
  (r dw c C : ℝ) (hdw : 1 < dw) (hc₀ : 0 < c) (hC : 0 < C)
  (hr₀ : 0 ≤ r) (γ : ℝ) (hγ : 0 < γ) (hγr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  (dh cV CV : ℝ) (hcV : 0 < cV) (hCV : 0 < CV) (hdim : dw*r=dh)
  (hvolL : ∀ x : X, ∀ R > 0, ENNReal.ofReal (cV*R^dh) ≤ μ (Metric.ball x R))
  (hvolU : ∀ x : X, ∀ R > 0, μ (Metric.ball x R) ≤ ENNReal.ofReal (CV*R^dh))
  {ν : Measure Ω} [ν.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω ν)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable)))

local notation "one" => (fun _ : X ↦ (1:ℝ))

local notation "ub" => SubGaussianKernelBounds.uniform_upper p r dw c C hc₀.le hC.le hu
local notation "Kr" => RieszKernel.kernel (2*γ) p
local notation "NN" => (memLp_top_of_bound aestronglyMeasurable_const 1
  (ae_of_all μ (fun _ ↦ norm_one.le)) : MemLp one ⊤ μ)
local notation "W" => fun β ↦ ColoredChaosJointField.field μ p k r C ub γ hγ hγr hC.le hD
  one measurable_const NN β D basis

variable (hAdm : Parameters.Admissible dh dw γ)

include s hB hp hlaw hadapt hsmp hc hstart hdw hc₀ hC hr₀ hl hu hcV hCV hdim hvolL hvolU hD hAdm in
/-- The positive-order source lower rate bound for the actual flat solution,
at every point whenever the literal real logarithmic moment has a limit. -/
theorem lower :
    ∃ κ : ℝ, 0 < κ ∧ ∀ β > 0, ∀ q > 1, ∀ (x : X) (ℓ : ℝ),
      Tendsto (fun t ↦ Real.log (∫ ω, W β ((t,x),ω)^q ∂ν)/t) atTop (𝓝 ℓ) →
      κ*q*(β^2*(q-1))^(dw/((1+2*γ)*dw-dh)) ≤ ℓ := by
  obtain ⟨δ,A,Cstar,hδ,_,hA,hCstar,hBall⟩ := RieszFiniteBallLower.bound μ p k s P B hB hp hlaw
    ℱ hadapt hsmp hc hstart r dw c C hdw hc₀ hC hr₀ γ hγ hγr hD hl hu dh cV CV hcV hCV hdim
    hvolL hvolU D basis
  obtain ⟨κ,hκ,hopt⟩ := BallTestingOptimization.lower_of_all_tests A Cstar dh dw γ hA hCstar
    (zero_lt_one.trans hdw) hAdm
  refine ⟨κ,hκ,?_⟩
  intro β hβ q hq x ℓ hRate
  apply hopt β hβ q hq ℓ
  intro R hR η hη
  let a := BallTestingOptimization.gaussianValue A Cstar β q dh (2*γ*dw) R η-Cstar*R^(-dw)
  have hq0 := zero_lt_one.trans hq
  have hn (t : ℝ) (ht : 0 < t) : 0 ≤ᵐ[ν] fun ω ↦ W β ((t,x),ω) := by
    have hn := RieszWickNonneg.chaos_ae_nonneg μ p k hp s r C hC.le ub γ hγ hγr hD P B hB
      hlaw ℱ hadapt hsmp one measurable_const NN (ae_of_all μ (fun _ ↦ zero_le_one)) β hβ.le
      t.toNNReal (by simpa only [Real.coe_toNNReal t ht.le] using ht) x (hstart x) D basis
    have ht' : 0 < (t.toNNReal : ℝ) := by simpa only [Real.coe_toNNReal t ht.le] using ht
    have he := ColoredChaosJointField.field_ae μ p k r C ub γ hγ hγr hC.le hD one measurable_const NN
      β D basis t.toNNReal ht' x
    filter_upwards [hn,he] with ω hω he
    change 0 ≤ W β ((t,x),ω)
    rw [← Real.coe_toNNReal t ht.le]
    change 0 ≤ ColoredChaosJointField.field μ p k r C ub γ hγ hγr hC.le hD one
      measurable_const NN β D basis ((t.toNNReal,x),ω)
    rw [he]
    exact hω
  have hNorm (t : ℝ) (ht : 0 < t) :
      lpNorm (fun ω ↦ W β ((t,x),ω)) (ENNReal.ofReal q) ν =
        (∫ ω, W β ((t,x),ω)^q ∂ν)^(1/q) := by
    have hm : Measurable (fun ω ↦ W β ((t,x),ω)) :=
      (ColoredChaosJointField.measurable_field μ p k r C ub γ hγ hγr hC.le hD one
        measurable_const NN β D basis).comp (measurable_const.prodMk measurable_id)
    rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top hm.aestronglyMeasurable,ENNReal.toReal_ofReal hq0.le,one_div]
    congr 1
    apply integral_congr_ae
    filter_upwards [hn t ht] with ω hω
    rw [Real.norm_of_nonneg hω]
  change q*a ≤ ℓ
  apply MomentRateFromNorm.lower (fun t : ℝ ↦ ∫ ω, W β ((t,x),ω)^q ∂ν) q ℓ δ a hq0 hδ _ _ hRate
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact integral_nonneg_of_ae ((hn t ht).mono (fun _ he ↦ Real.rpow_nonneg he q))
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have h := hBall β hβ q hq x R hR η hη t.toNNReal (Real.toNNReal_pos.mpr ht)
    rw [Real.coe_toNNReal t ht.le,hNorm t ht] at h
    have he : a = A*β*η*R^(2*γ*dw)-Cstar*R^(-dw)-Cstar*η^2*R^(dh+2*γ*dw)/(2*(q-1)) := by
      dsimp only [a,BallTestingOptimization.gaussianValue]
      ring
    rwa [he]
end BCCK.RieszMomentLowerRate
