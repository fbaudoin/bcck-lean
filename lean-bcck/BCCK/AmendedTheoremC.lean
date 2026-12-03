module
public import BCCK.AmendedTheoremA
public import BCCK.ColoredCanonicalLyapunov

/-! # Theorem C in the amended class

For every real `q ≥ 1` there is one finite `ℓ ≥ 0` such that, for every point `x`, every
nonzero nonnegative bounded `u₀`, and every positive-order solution `s` with data `u₀` in the
class of the revised Definition `def:mild-PAM-solution`,
`log E[s(t,x)^q] / t → ℓ`. The rate is the one of `ColoredCanonicalLyapunov.exists_rate`;
the identification of Theorem A transfers it. The white branch is
`SourceWhiteLyapunovRate.exists_rate`, which already covers every original solution.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false

namespace BCCK.AmendedTheoremC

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
  {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))
  (dh CV cv : ℝ) (hCV : 0 < CV) (hcv : 0 < cv)
  (hLower : ∀ x : X, ∀ R > 0, ENNReal.ofReal (cv*R^dh) ≤ μ (Metric.ball x R))
  (hUpper : ∀ x : X, ∀ R > 0, μ (Metric.ball x R) ≤ ENNReal.ofReal (CV*R^dh))

local notation "ub" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu

include s hB hcont hlaw hadapt hsmp hstart hβ hdw hl hu hc hC hγ h2γr hD hCV hcv hLower hUpper in
/-- **Theorem C, positive order, amended class.** -/
theorem exists_rate (o : X) (q : ℝ) (hq : 1 ≤ q) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ∀ (x : X) (u₀ : X → ℝ), Measurable u₀ → MemLp u₀ ⊤ μ →
      0 ≤ᵐ[μ] u₀ → ¬ u₀ =ᵐ[μ] 0 →
      ∀ v : ColoredMildCompetitor.Solution μ p heat.measurable γ D basis u₀ β,
        ColoredBoundedUniqueness.Bounded μ p heat γ u₀ β D basis v →
        Tendsto (fun t : ℝ ↦ Real.log (∫ ω, v.value ((t.toNNReal,x),ω)^q ∂P)/t)
          atTop (𝓝 ℓ) := by
  obtain ⟨ℓ, hℓ, h⟩ := ColoredCanonicalLyapunov.exists_rate μ p heat s Q B hB hcont hlaw ℱ
    hadapt hsmp hstart β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis
    dh CV cv hCV hcv hLower hUpper o q hq
  refine ⟨ℓ, hℓ, fun x u₀ hu₀ hb h₀ hne v hv ↦ (h x u₀ hu₀ hb h₀ hne).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have hT : (0 : ℝ) < (t.toNNReal : ℝ) := by rwa [Real.coe_toNNReal t ht.le]
  have h1 := ColoredChaosJointField.field_ae μ p heat r C ub γ hγ h2γr hC.le hD u₀ hu₀ hb β
    D basis (t.toNNReal : ℝ) hT x
  have h2 := AmendedTheoremA.Colored.ae_eq_chaos μ p heat r C hC.le ub γ hγ h2γr hD u₀ hu₀ hb β
    t.toNNReal hT x D basis v hv
  have e := h2.trans h1.symm
  rw [Real.coe_toNNReal t ht.le] at e
  have hi : ∫ ω, v.value ((t.toNNReal,x),ω)^q ∂P =
      ∫ ω, ColoredChaosJointField.field μ p heat r C ub γ hγ h2γr hC.le hD u₀ hu₀ hb β
        D basis ((t,x),ω)^q ∂P :=
    integral_congr_ae (e.mono fun ω h ↦ by simp only [h])
  rw [hi]

end BCCK.AmendedTheoremC
