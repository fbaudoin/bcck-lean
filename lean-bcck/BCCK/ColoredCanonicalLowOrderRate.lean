module
public import BCCK.ColoredCanonicalIntermittency
public import BCCK.LowOrderMomentRate

/-! # Subquadratic bounds for the original canonical positive-order Lyapunov family -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ColoredCanonicalLowOrderRate
open FundamentalWhiteJoint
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
  (hPath : ∀ x, ∀ᵐ ω ∂Q x, Continuous (fun t ↦ B t ω))
  (hstart : ∀ x, ∀ᵐ ω ∂Q x, B 0 ω = x)
  (r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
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
local notation "one" => (fun _ : X ↦ (1:ℝ))
local notation "NN" => (memLp_top_of_bound aestronglyMeasurable_const 1
  (ae_of_all μ (fun _ ↦ norm_one.le)) : MemLp one ⊤ μ)
local notation "W" => fun b f hf hb ↦
  ColoredChaosJointField.field μ p heat r C ub γ hγ h2γr hC.le hD f hf hb b D basis
variable (hdim : dw*r = dh) (hAdm : Parameters.Admissible dh dw γ)

include s hB hcont hlaw hadapt hsmp hPath hstart hdw hl hCV hcv hLower hUpper hdim hAdm in
/-- One actual canonical rate family has the exact two interpolation inequalities,
with its original signed-noise construction and every nonzero nonnegative initial class. -/
theorem bounds (o : X) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ β > 0, ∃ Λ : ℝ → ℝ,
      (∀ q ≥ 1, ∀ (x : X) (u₀ : X → ℝ) (hu₀ : Measurable u₀) (hb : MemLp u₀ ⊤ μ),
        0 ≤ᵐ[μ] u₀ → ¬ u₀ =ᵐ[μ] 0 →
        Tendsto (fun t ↦ Real.log (∫ ω, W β u₀ hu₀ hb ((t,x),ω)^q ∂P)/t)
          atTop (𝓝 (Λ q))) ∧
      ∀ q ∈ Ioo (1:ℝ) 2, Λ q ≤ (q-1)*Λ 2 ∧
        Λ q ≤ 2*C₀*(q-1)*β^(2*(dw/((1+2*γ)*dw-dh))) := by
  obtain ⟨_,C₀,_,hC₀,hbounds⟩ := ColoredCanonicalQuantitativeRate.bounds μ p heat s Q
    B hB hcont hlaw ℱ hadapt hsmp hPath hstart r dw c C hdw hc hC γ hγ h2γr hD hl hu D
    basis dh CV cv hCV hcv hLower hUpper hdim hAdm o
  refine ⟨C₀,hC₀,?_⟩
  intro β hβ
  obtain ⟨Λ,h₁,hconv,_,_,hrate⟩ := ColoredCanonicalIntermittency.exists_family μ p heat s Q
    B hB hcont hlaw ℱ hadapt hsmp hPath hstart r dw c C hdw hc hC γ hγ h2γr hD hl hu D
    basis dh CV cv hCV hcv hLower hUpper hdim hAdm o β hβ
  obtain ⟨ℓ,_,hℓ,_,h₂⟩ := hbounds β hβ 2 (by norm_num)
  have hOne : ¬ (one : X → ℝ) =ᵐ[μ] 0 := by
    have hμ : μ (Metric.ball o 1) ≠ 0 := by
      apply ne_of_gt
      refine (ENNReal.ofReal_pos.mpr ?_).trans_le (hLower o 1 zero_lt_one)
      simpa only [Real.one_rpow,mul_one] using hcv
    intro hOne
    have hzero : μ Set.univ = 0 := by
      apply ae_iff.mp at hOne
      simpa using hOne
    exact hμ (measure_mono_null (Set.subset_univ _) hzero)
  have hpos : 0 ≤ᵐ[μ] (one : X → ℝ) := ae_of_all _ (fun _ ↦ zero_le_one)
  have he : Λ 2 = ℓ := tendsto_nhds_unique
    (hrate 2 (by norm_num) o one measurable_const NN hpos hOne)
    (hℓ o one measurable_const NN hpos hOne)
  refine ⟨Λ,hrate,?_⟩
  intro q hq
  have h := LowOrderMomentRate.upper_of_convex Λ hconv h₁ q hq.1 hq.2.le
  refine ⟨h, LowOrderMomentRate.upper_of_second q β C₀ _ (Λ q) (Λ 2) hq.1 hβ h ?_⟩
  rw [he]
  exact h₂ le_rfl

end BCCK.ColoredCanonicalLowOrderRate
