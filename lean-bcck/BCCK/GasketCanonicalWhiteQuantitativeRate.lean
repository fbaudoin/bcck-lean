module
public import BCCK.GasketCanonicalRateDilation
public import BCCK.SourceWhiteRateUpper

/-! # The sharp white bounds on the actual canonical gasket rate -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal BCCK.GasketDilationSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.GasketCanonicalWhiteQuantitativeRate
open GasketDilationSpace GasketDimensions GasketNormalizedMeasure
open GasketCanonicalSolutionDilation GasketCanonicalRateDilation GasketCanonicalStrongMarkov

local instance : SigmaFinite normalized := GasketNormalizedMeasure.sigmaFinite
local notation "μ" => normalized
local notation "p" => GasketCanonicalHeat.kernel
local notation "o" => GasketInfinitePaths.zero
local notation "Q" => GasketMeasurablePathKernel.law
local notation "s" => GasketSourceHeatData.semigroupData

private theorem unchanged_zeroExtend : PositiveTimeHeat.zeroExtend p = p := by
  funext t x y
  by_cases ht : 0 < t
  · exact PositiveTimeHeat.zeroExtend_of_pos p ht x y
  · simp only [PositiveTimeHeat.zeroExtend_of_nonpos p (le_of_not_gt ht)]
    exact (PositiveTimeHeat.zeroExtend_of_nonpos _ (le_of_not_gt ht) x y).symm

private theorem measurable_process : Measurable (Function.uncurry state) :=
  StrongMarkovStateProperty.measurable_process_of_continuous_paths state measurable_state state_continuous

private theorem ae_continuous :
    ∀ x, ∀ᵐ a ∂Q x, Continuous (fun t ↦ state t a) :=
  fun _ ↦ Eventually.of_forall state_continuous

private theorem conditional_state :
    StrongMarkovStateProperty.FiniteStoppingConditional Q filtration state :=
  StrongMarkovStateProperty.finiteStoppingConditional_of_state Q filtration state strongMarkov

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] {ι : Type*}
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

private theorem represented_by_white (k : ℝ → Space → Space → ℝ) (hk : k = p)
    (heat : SourceHeatKernelProperties.Properties μ k)
    (C : ℝ) (hC : 0 ≤ C) (hu : ∀ t > 0, ∀ x y : Space, k t x y ≤ C*t^(-exponent))
    (β : ℝ) (f : Space → ℝ) (hf : Measurable f) (hb : MemLp f ∞ μ)
    (v : WhiteMildCompetitor.Solution μ k heat.measurable D basis f β)
    (t : ℝ) (ht : 0 < t) (x : Space) :
    (fun ω ↦ v.value ((t.toNNReal,x),ω)) =ᵐ[P]
      (fun ω ↦ white D basis β f hf hb ((t,x),ω)) := by
  subst k
  have h := WhiteMildChaosCoefficients.field_ae μ p heat.measurable heat.nonneg heat.mass heat.symmetric
    heat.chapman exponent C (fun t ht x ↦ hu t ht x x) exponent_lt_one hC β f hf hb
    D basis v t.toNNReal (by simpa only [Real.coe_toNNReal t ht.le] using ht) x
  rw [Real.coe_toNNReal t ht.le] at h
  exact h.trans (GasketCanonicalFieldBounds.white_ae C hC hu D basis β f hf hb t ht x)

/-- Positive structural constants for the actual canonical white rate are
uniform in coupling and real order. The upper bound has the paper's exact range. -/
theorem bounds :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
      (∀ β > 0, ∀ (q : ℝ) (hq : 1 < q),
        K₁*q*(β^2*(q-1))^(walk/(walk-hausdorff)) ≤ whiteRate D basis q hq.le β) ∧
      ∀ β > 0, ∀ (q : ℝ) (hq : 2 ≤ q),
        whiteRate D basis q (one_le_two.trans hq) β ≤ K₂*q*(β^2*(q-1))^(walk/(walk-hausdorff)) := by
  obtain ⟨v,V,hv,hV,hVol⟩ := GasketEuclideanHeatBounds.ahlfors
  obtain ⟨c,C,hc,hC,hSG⟩ := GasketEuclideanHeatBounds.subgaussian
  let hVL x r hr := (hVol x r hr).1
  let hVU x r hr := (hVol x r hr).2
  have hL (t : ℝ) (ht : 0 < t) (x y : Space) :
      c * t^(-hausdorff/walk) * Real.exp (-(C*(dist x y^walk/t)^(1/(walk-1)))) ≤ p t x y := by
    simpa only [neg_div] using (hSG t ht x y).1
  have hU (t : ℝ) (ht : 0 < t) (x y : Space) :
      p t x y ≤ C * t^(-hausdorff/walk) * Real.exp (-(c*(dist x y^walk/t)^(1/(walk-1)))) := by
    simpa only [neg_div] using (hSG t ht x y).2
  let hp := GasketCanonicalHeat.continuousOn_kernel
  let hLaw := GasketTransitionLawIntegration.transition_density
  let hAdapt := GasketCanonicalUsualMarkov.adapted_state
  let Λ β q := SourceWhiteRateFamily.rate μ o hausdorff walk v V hv hVL hVU p hp
    c C hc hC hL hU s Q state measurable_process filtration hAdapt hLaw conditional_state
    ae_continuous positive_hausdorff two_le_walk hausdorff_lt_walk β hV D basis q
  have hAgreement (β q : ℝ) (hq : 1 ≤ q) : Λ β q = whiteRate D basis q hq β := by
    let field := SourceWhiteRateFamily.flat μ o hausdorff walk v V hv hVL hVU p hp
      c C hc hC hL hU s Q state measurable_process filtration hLaw conditional_state
      positive_hausdorff two_le_walk hausdorff_lt_walk β D basis
    have hOld := SourceWhiteRateFamily.flat_has_rate μ o hausdorff walk v V hv hVL hVU p hp
      c C hc hC hL hU s Q state measurable_process filtration hAdapt hLaw conditional_state
      ae_continuous positive_hausdorff two_le_walk hausdorff_lt_walk β hV D basis q hq o
    have hOne : ¬ (fun _ : Space ↦ (1:ℝ)) =ᵐ[μ] 0 :=
      SourceWhiteRateFamily.one_not_ae_zero μ o hausdorff v hv hVL
    have hNew := (whiteRate_spec D basis q hq β).2 o (fun _ ↦ 1) measurable_const (memLp_top_const 1)
      (Eventually.of_forall (fun _ ↦ zero_le_one)) hOne
    have hu := FundamentalWhiteNorm.uniform_upper p exponent walk c C hc hC
      (fun t ht x y ↦ (hSG t ht x y).2)
    have hu' (t : ℝ) (ht : 0 < t) (x y : Space) :
        PositiveTimeHeat.zeroExtend p t x y ≤ C*t^(-exponent) := by
      rw [PositiveTimeHeat.zeroExtend_of_pos p ht]
      exact hu t ht x y
    apply tendsto_nhds_unique _ hNew
    refine hOld.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have hheat : SourceHeatKernelProperties.Properties μ (PositiveTimeHeat.zeroExtend p) := by
      rw [unchanged_zeroExtend]
      exact GasketSourceHeatData.kernelProperties
    have he := represented_by_white D basis (PositiveTimeHeat.zeroExtend p) unchanged_zeroExtend
      hheat C hC.le hu' β (fun _ ↦ 1) measurable_const (memLp_top_const 1) field t ht o
    exact congrArg (fun a : ℝ ↦ Real.log a/t)
      (integral_congr_ae (he.mono (fun _ hω ↦ congrArg (· ^ q) hω)))
  obtain ⟨K₁,hK₁,hLo⟩ := SourceWhiteIntermittency.lower_scaling μ o hausdorff walk v V hv hVL hVU p hp
    c C hc hC hL hU s Q state measurable_process filtration hAdapt hLaw conditional_state ae_continuous
    positive_hausdorff two_le_walk hausdorff_lt_walk hV D basis
  obtain ⟨K₂,hK₂,hHi⟩ := SourceWhiteRateUpper.upper_scaling μ o hausdorff walk v V hv hVL hVU p hp
    c C hc hC hL hU s Q state measurable_process filtration hAdapt hLaw conditional_state ae_continuous
    positive_hausdorff two_le_walk hausdorff_lt_walk hV D basis
  refine ⟨K₁,K₂,hK₁,hK₂,?_,?_⟩
  · intro β hβ q hq
    rw [← hAgreement β q hq.le]
    exact hLo β hβ q hq
  · intro β hβ q hq
    rw [← hAgreement β q (one_le_two.trans hq)]
    exact hHi β hβ q hq

end BCCK.GasketCanonicalWhiteQuantitativeRate
