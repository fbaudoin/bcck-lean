module
public import BCCK.SourceHeatHalfTimeDerivative
public import BCCK.HeatMultiplierAnalytic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # Positive-time analyticity of the actual original heat operators and rows -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.SourceHeatHalfTimeDerivative

open HeatResolventComplexification

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)

local notation "H" => Lp ℝ 2 μ
local notation "K" => Lp ℂ 2 μ
local notation "P" => SourceSemigroupKernelSymmetry.extend s.operator
local notation "Pc" => HeatComplexEvolution.evolution μ p k.measurable k.nonneg k.mass k.symmetric r C hu
local notation "row" => HeatRows.row μ p k.measurable k.symmetric k.chapman
local notation "hc" =>
  SourceHeatGeneratorIdentification.orbitContinuous μ p k.measurable k.nonneg k.mass k.symmetric r C hu s

include s in
/-- The genuine original complex heat operators are real analytic in operator norm
throughout the positive time domain. -/
theorem analyticAt_complexEvolution (t : ℝ) (ht : 0 < t) : AnalyticAt ℝ Pc t := by
  let L := HeatResolventRangeCalculus.calculus μ p k.measurable k.nonneg
    k.mass k.symmetric r C hu hc k.chapman
  have h : AnalyticAt ℝ (L ∘ HeatResolventRangeCalculus.phi) t :=
    AnalyticAt.comp (L.analyticAt (HeatResolventRangeCalculus.phi t))
      (HeatMultiplierAnalytic.analyticAt_phi t ht)
  apply h.congr
  filter_upwards [eventually_gt_nhds ht] with u hu'
  exact (HeatResolventReconstruction.evolution_eq_candidate μ p k.measurable k.nonneg
    k.mass k.symmetric r C hu hc k.chapman u hu'.le).symm

private def realRestriction : (K →L[ℂ] K) →L[ℝ] H →L[ℝ] H :=
  ((ContinuousLinearMap.compL ℝ H K H).flip (ofReal μ)).comp
    (((ContinuousLinearMap.compL ℝ K K H) (realPart μ)).comp
      (ContinuousLinearMap.restrictScalarsIsometry ℂ K K ℝ ℝ).toContinuousLinearMap)

private theorem realRestriction_evolution (t : ℝ) : realRestriction μ (Pc t) = P t := by
  ext f : 1
  change realPart μ (Pc t (ofReal μ f)) = P t f
  rw [HeatComplexEvolution.evolution_ofReal, HeatResolventComplexification.realPart_ofReal,
    SourceHeatGeneratorIdentification.evolution_eq_extend μ p k.measurable
      k.nonneg k.mass k.symmetric r C hu s]

include k hu in
/-- The given original real heat semigroup is analytic in its actual operator norm
at each positive time. -/
theorem analyticAt_evolution (t : ℝ) (ht : 0 < t) : AnalyticAt ℝ P t := by
  have h := AnalyticAt.comp ((realRestriction μ).analyticAt (Pc t))
    (analyticAt_complexEvolution μ p k r C hu s t ht)
  have he : realRestriction μ ∘ Pc = P := funext (realRestriction_evolution μ p k r C hu s)
  rwa [he] at h

include k hu s in
/-- Each fixed-point kernel orbit is analytic on positive real times, via literal
CK on genuine original rows and the analytic operator family. -/
theorem analyticAt_kernel (x z : X) (t : ℝ) (ht : 0 < t) :
    AnalyticAt ℝ (fun u : ℝ ↦ p u x z) t := by
  let a := t / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have hcut : 2 * a < t := by dsimp [a]; linarith
  let A : (K →L[ℂ] K) →L[ℝ] ℝ :=
    Complex.reCLM.comp (((innerSL ℂ (ofReal μ (row a ha x))).comp
      (ContinuousLinearMap.apply ℂ K (ofReal μ (row a ha z)))).restrictScalars ℝ)
  have hAna : AnalyticAt ℝ (A ∘ Pc) (t - 2 * a) :=
    AnalyticAt.comp (A.analyticAt (Pc (t - 2 * a)))
      (analyticAt_complexEvolution μ p k r C hu s _ (sub_pos.mpr hcut))
  have hshift : AnalyticAt ℝ (fun u : ℝ ↦ u - 2 * a) t :=
    analyticAt_id.sub analyticAt_const
  have h := hAna.comp (f := fun u : ℝ ↦ u - 2 * a) (x := t) hshift
  apply h.congr
  filter_upwards [eventually_gt_nhds hcut] with u hu'
  change HeatKernelTimeDerivative.pairing μ p k.measurable k.nonneg k.mass k.symmetric
    r C hu k.chapman a ha x z (u - 2 * a) = p u x z
  rw [HeatKernelTimeDerivative.pairing_eq_kernel μ p k.measurable k.nonneg k.mass k.symmetric
    r C hu k.chapman a ha x z _ (sub_pos.mpr hu'), sub_add_cancel]

include k hu s in
/-- The derivative of the original heat kernel is continuous at positive times by
analyticity of the genuine semigroup acting on original heat rows. -/
theorem continuousOn_derivative_of_analytic (x z : X) :
    ContinuousOn (deriv (fun u : ℝ ↦ p u x z)) (Ioi (0 : ℝ)) := by
  intro t ht
  exact (analyticAt_kernel μ p k r C hu s x z t ht).deriv.continuousAt.continuousWithinAt

/-- The original generator pairing of the two half-time heat rows, for positive times. -/
def halfTimePairing (x z : X) (t : ℝ) : ℝ :=
  if ht : 0 < t then
    inner ℝ (generatorRow μ p k r C hu s (t / 2) (half_pos ht) x)
      (row (t / 2) (half_pos ht) z)
  else 0

/-- The literal half-time pairing varies continuously at every positive time. -/
theorem continuousOn_halfTimePairing (x z : X) :
    ContinuousOn (halfTimePairing μ p k r C hu s x z) (Ioi (0 : ℝ)) := by
  apply (continuousOn_derivative_of_analytic μ p k r C hu s x z).congr
  intro t ht
  have ht' : 0 < t := ht
  rw [halfTimePairing, dite_eq_left ht', deriv_kernel_halfTime μ p k r C hu s t ht' x z]

end BCCK.SourceHeatHalfTimeDerivative
