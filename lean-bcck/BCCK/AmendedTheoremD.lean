module
public import BCCK.AmendedTheoremA
public import BCCK.ColoredCanonicalQuantitativeRate
public import BCCK.ColoredCanonicalIntermittency

/-! # Theorem D in the amended class (positive order)

There are `K₁, K₂ > 0`, chosen before the coupling and the moment order, such that for every
`β > 0` there is one rate function `Λ` with `Λ 1 = 0`, `q ↦ Λ q / q` strictly increasing on
`[1,∞)` and divergent, the lower bound for `q > 1` and the upper bound for `q ≥ 2`; and `Λ q`
is the Lyapunov exponent of order `q` of every solution in the class of the revised
Definition `def:mild-PAM-solution` with nonzero nonnegative bounded data, at every point.
The bounds and the family come from `ColoredCanonicalQuantitativeRate.bounds` and
`ColoredCanonicalIntermittency.exists_family`; they are identified by uniqueness of limits.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false

namespace BCCK.AmendedTheoremD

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
  {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))
  (dh CV cv : ℝ) (hCV : 0 < CV) (hcv : 0 < cv)
  (hLower : ∀ x : X, ∀ R > 0, ENNReal.ofReal (cv*R^dh) ≤ μ (Metric.ball x R))
  (hUpper : ∀ x : X, ∀ R > 0, μ (Metric.ball x R) ≤ ENNReal.ofReal (CV*R^dh))
  (hdim : dw*r = dh) (hAdm : Parameters.Admissible dh dw γ)

local notation "ub" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "W" => fun b f hf hb ↦
  ColoredChaosJointField.field μ p heat r C ub γ hγ h2γr hC.le hD f hf hb b D basis

include hc hC hu hγ h2γr hD in
/-- The moments of every solution in the amended class are those of the chaos field. -/
theorem moment_eq (β : ℝ) (u₀ : X → ℝ) (hu₀ : Measurable u₀) (hb : MemLp u₀ ⊤ μ)
    (v : ColoredMildCompetitor.Solution μ p heat.measurable γ D basis u₀ β)
    (hv : ColoredBoundedUniqueness.Bounded μ p heat γ u₀ β D basis v)
    (q : ℝ) (x : X) (t : ℝ) (ht : 0 < t) :
    ∫ ω, v.value ((t.toNNReal,x),ω)^q ∂P = ∫ ω, W β u₀ hu₀ hb ((t,x),ω)^q ∂P := by
  have hT : (0 : ℝ) < (t.toNNReal : ℝ) := by rwa [Real.coe_toNNReal t ht.le]
  have h1 := ColoredChaosJointField.field_ae μ p heat r C ub γ hγ h2γr hC.le hD u₀ hu₀ hb β
    D basis (t.toNNReal : ℝ) hT x
  have h2 := AmendedTheoremA.Colored.ae_eq_chaos μ p heat r C hC.le ub γ hγ h2γr hD u₀ hu₀ hb β
    t.toNNReal hT x D basis v hv
  have e := h2.trans h1.symm
  rw [Real.coe_toNNReal t ht.le] at e
  exact integral_congr_ae (e.mono fun ω h ↦ by simp only [h])

include s hB hcont hlaw hadapt hsmp hPath hstart hdw hl hu hc hC hγ h2γr hD
  hCV hcv hLower hUpper hdim hAdm in
/-- **Theorem D, positive order, amended class.** -/
theorem main (o : X) :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ ∀ β > 0, ∃ Λ : ℝ → ℝ,
      Λ 1 = 0 ∧ StrictMonoOn (fun q ↦ Λ q / q) (Ici 1) ∧
      Tendsto (fun q ↦ Λ q / q) atTop atTop ∧
      (∀ q > 1, K₁*q*(β^2*(q-1))^(dw/((1+2*γ)*dw-dh)) ≤ Λ q) ∧
      (∀ q ≥ 2, Λ q ≤ K₂*q*(β^2*(q-1))^(dw/((1+2*γ)*dw-dh))) ∧
      ∀ q ≥ 1, ∀ (x : X) (u₀ : X → ℝ), Measurable u₀ → MemLp u₀ ⊤ μ →
        0 ≤ᵐ[μ] u₀ → ¬ u₀ =ᵐ[μ] 0 →
        ∀ v : ColoredMildCompetitor.Solution μ p heat.measurable γ D basis u₀ β,
          ColoredBoundedUniqueness.Bounded μ p heat γ u₀ β D basis v →
          Tendsto (fun t : ℝ ↦ Real.log (∫ ω, v.value ((t.toNNReal,x),ω)^q ∂P)/t)
            atTop (𝓝 (Λ q)) := by
  obtain ⟨K₁, K₂, hK₁, hK₂, hK⟩ := ColoredCanonicalQuantitativeRate.bounds μ p heat s Q B hB
    hcont hlaw ℱ hadapt hsmp hPath hstart r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
    dh CV cv hCV hcv hLower hUpper hdim hAdm o
  refine ⟨K₁, K₂, hK₁, hK₂, fun β hβ ↦ ?_⟩
  obtain ⟨Λ, h1Λ, -, hmono, hdiv, hrate⟩ := ColoredCanonicalIntermittency.exists_family μ p heat
    s Q B hB hcont hlaw ℱ hadapt hsmp hPath hstart r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
    dh CV cv hCV hcv hLower hUpper hdim hAdm o β hβ
  -- the constant initial profile identifies the two rates
  have hμ : μ ≠ 0 := by
    intro h0
    have hpos : (0:ℝ≥0∞) < ENNReal.ofReal (cv*1^dh) :=
      ENNReal.ofReal_pos.2 (by rw [Real.one_rpow, mul_one]; exact hcv)
    have h := hpos.trans_le (hLower o 1 one_pos)
    simp [h0] at h
  have hNN : MemLp (fun _ : X ↦ (1:ℝ)) ⊤ μ :=
    memLp_top_of_bound aestronglyMeasurable_const 1 (ae_of_all μ (fun _ ↦ norm_one.le))
  have h0 : 0 ≤ᵐ[μ] (fun _ : X ↦ (1:ℝ)) := ae_of_all μ (fun _ ↦ zero_le_one)
  have hne : ¬ (fun _ : X ↦ (1:ℝ)) =ᵐ[μ] 0 := by
    intro h
    have : (ae μ).NeBot := ae_neBot.2 hμ
    obtain ⟨y, hy⟩ := h.exists
    simp at hy
  have hid : ∀ q ≥ 1, ∀ ℓ : ℝ, (∀ (x : X) (u₀ : X → ℝ) (hu₀ : Measurable u₀)
      (hb : MemLp u₀ ⊤ μ), 0 ≤ᵐ[μ] u₀ → ¬ u₀ =ᵐ[μ] 0 →
      Tendsto (fun t ↦ Real.log (∫ ω, W β u₀ hu₀ hb ((t,x),ω)^q ∂P)/t) atTop (𝓝 ℓ)) →
      ℓ = Λ q := fun q hq ℓ hℓ ↦
    tendsto_nhds_unique (hℓ o _ measurable_const hNN h0 hne)
      (hrate q hq o _ measurable_const hNN h0 hne)
  refine ⟨Λ, h1Λ, hmono, hdiv, fun q hq ↦ ?_, fun q hq ↦ ?_, ?_⟩
  · obtain ⟨ℓ, -, hℓ, hlow, -⟩ := hK β hβ q hq.le
    rw [← hid q hq.le ℓ hℓ]
    exact hlow hq
  · obtain ⟨ℓ, -, hℓ, -, hup⟩ := hK β hβ q (by linarith)
    rw [← hid q (by linarith) ℓ hℓ]
    exact hup hq
  · intro q hq x u₀ hu₀ hb hu₀n hne' v hv
    refine (hrate q hq x u₀ hu₀ hb hu₀n hne').congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [moment_eq μ p heat r dw c C hc hC γ hγ h2γr hD hu D basis β u₀ hu₀ hb v hv q x t ht]

end BCCK.AmendedTheoremD
