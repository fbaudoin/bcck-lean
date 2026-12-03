module
public import BCCK.SourceWhiteRateFamily
public import BCCK.MomentRateConvexity
/-! # Convexity of the actual original white Lyapunov family

Actual finite moments of the original flat field and Hölder's inequality give
convexity on the closed real-order domain [1,∞). -/

@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.SourceWhiteRateConvexity
variable {X A Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [mA : MeasurableSpace A] [MeasurableSpace Ω]
  (μ : Measure X) (o : X) (dh dw cμ Cμ : ℝ) (hcμ : 0 < cμ)
  (hlower : ∀ x : X, ∀ R : ℝ, 0 < R →
    ENNReal.ofReal (cμ * R ^ dh) ≤ μ (Metric.ball x R))
  (hupper : ∀ x : X, ∀ R : ℝ, 0 < R →
    μ (Metric.ball x R) ≤ ENNReal.ofReal (Cμ * R ^ dh))
  (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
  (cH CH : ℝ) (hcH : 0 < cH) (hCH : 0 < CH)
  (hl : ∀ t > 0, ∀ x y, cH * t ^ (-dh / dw) *
    Real.exp (-(CH * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ CH * t ^ (-dh / dw) *
    Real.exp (-(cH * (dist x y ^ dw / t) ^ (1 / (dw - 1)))))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (P : X → Measure A) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (ℱ : Filtration ℝ≥0 mA) (hadapt : Adapted ℱ B)
  (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ E : Set X, MeasurableSet E →
    (P x).real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingConditional P ℱ B)
  (hcontinuous : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun t ↦ B t ω))
  (hdh : 0 < dh) (hdw : 2 ≤ dw) (hrec : dh < dw) (β : ℝ) (hCμ : 0 < Cμ)
  {ν : Measure Ω} [ν.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω ν)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

local notation "k" => PositiveTimeHeat.zeroExtend p
local notation "trans" => SourceStrongMarkovData.transitionData_of_joint μ p P ℱ B hB hlaw hsmp
local notation "heat" => SourceWhiteMild.kernel_properties μ o dh dw cμ Cμ hcμ hlower hupper
  p hp cH CH hcH hCH hl hu s trans
local notation "Σμ" => AhlforsMeasure.sigmaFinite o dh Cμ hupper
local notation "SC" => AhlforsSeparability.secondCountable_of_ahlfors o dh cμ Cμ hcμ hlower hupper
set_option quotPrecheck false in
local notation "Sol" => fun u₀ ↦
  letI : SigmaFinite μ := Σμ
  letI : SecondCountableTopology X := SC
  WhiteMildCompetitor.Solution μ k (heat).measurable D basis u₀ β

local notation "Λ" => fun b q ↦ SourceWhiteRateFamily.rate μ o dh dw cμ Cμ hcμ hlower hupper
  p hp cH CH hcH hCH hl hu s P B hB ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec b hCμ D basis q
local notation "F" => SourceWhiteRateFamily.flat μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH
  hcH hCH hl hu s P B hB ℱ hlaw hsmp hdh hdw hrec β D basis

/-- Hölder proves convexity of the actual original white rate on the exact source domain. -/
theorem convex_rate : ConvexOn ℝ (Ici 1) (Λ β) := by
  let : SigmaFinite μ := Σμ
  let : SecondCountableTopology X := SC
  let : IsProbabilityMeasure ν := D.gaussian.isProbabilityMeasure
  let Y (t : ℝ) (ω : Ω) := max 0 ((F).value ((t.toNNReal,o),ω))
  have hm (t : ℝ) : Measurable (Y t) := measurable_const.max
    ((F).measurable.comp (measurable_const.prodMk measurable_id))
  have hn (t : ℝ) (ω : Ω) : 0 ≤ Y t ω := le_max_left _ _
  have hAE (t : ℝ) (ht : 0 < t) : Y t =ᵐ[ν] fun ω ↦ (F).value ((t.toNNReal,o),ω) := by
    have hh := SourceWhiteRateFamily.flat_nonneg μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH
      hcH hCH hl hu s P B hB ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec β D basis
      t.toNNReal (by simpa only [Real.coe_toNNReal t ht.le] using ht) o
    exact hh.mono (fun ω hω ↦ max_eq_right hω)
  have hi (t : ℝ) (ht : 0 < t) (q : ℝ) (hq : 1 ≤ q) :
      Integrable (fun ω ↦ Y t ω^q) ν := by
    have hh := SourceWhiteRateFamily.flat_memLp μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH
      hcH hCH hl hu s P B hB ℱ hlaw hsmp hdh hdw hrec β D basis q
      t.toNNReal (by simpa only [Real.coe_toNNReal t ht.le] using ht) o
    have hx := hh.ae_eq (hAE t ht).symm
    exact (PAM.LpMomentComparison.integrable_abs_rpow (zero_lt_one.trans_le hq) hx).congr
      (ae_of_all ν (fun ω ↦ by
        change |Y t ω|^q = Y t ω^q
        rw [abs_of_nonneg (hn t ω)]))
  have hmean (t : ℝ) (ht : 0 < t) : (∫ ω, Y t ω ∂ν) = 1 :=
    (integral_congr_ae (hAE t ht)).trans
      (SourceWhiteRateFamily.flat_mean μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH hcH hCH
        hl hu s P B hB ℱ hlaw hsmp hdh hdw hrec β D basis t ht o)
  have hpos (t : ℝ) (ht : 0 < t) (q : ℝ) (hq : 1 ≤ q) : 0 < ∫ ω, Y t ω^q ∂ν := by
    have hh := PAM.LogMomentConvexity.moment_le_moment_rpow (μ := ν) (p := (1:ℝ))
      (q := q) (hn t) zero_lt_one hq (hi t ht q hq)
    simp only [Real.rpow_one,hmean t ht] at hh
    have hnonneg : 0 ≤ ∫ ω, Y t ω^q ∂ν := integral_nonneg (fun ω ↦ Real.rpow_nonneg (hn t ω) q)
    by_contra! hnot
    have hz := le_antisymm hnot hnonneg
    rw [hz,Real.zero_rpow (one_div_pos.mpr (zero_lt_one.trans_le hq)).ne'] at hh
    norm_num at hh
  have hRate (q : ℝ) (hq : 1 ≤ q) :
      Tendsto (fun t ↦ Real.log (∫ ω, Y t ω^q ∂ν)/t) atTop (𝓝 (Λ β q)) := by
    apply (SourceWhiteRateFamily.flat_has_rate μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH
      hcH hCH hl hu s P B hB ℱ hadapt hlaw hsmp hcontinuous
      hdh hdw hrec β hCμ D basis q hq o).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (congrArg (fun m : ℝ ↦ Real.log m/t)
      (integral_congr_ae ((hAE t ht).mono (fun ω hω ↦ congrArg (·^q) hω)))).symm
  exact MomentRateConvexity.convex ν Y hm hn hi hpos (Λ β) hRate
end BCCK.SourceWhiteRateConvexity
