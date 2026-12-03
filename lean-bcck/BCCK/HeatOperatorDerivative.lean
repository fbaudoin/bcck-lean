module

public import BCCK.HeatMultiplierDerivative
public import BCCK.HeatResolventReconstruction

/-! # Actual original heat evolution has a positive-time operator norm C¹ derivative

The genuine supremum-norm multiplier derivative passes through the actual
bounded-resolvent CFC, then the proved original heat reconstruction. The
original unbounded generator is never replaced by a bounded generator.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.HeatOperatorDerivative
open HeatResolventRangeCalculus

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hc : HeatLaplaceResolvent.OrbitContinuous μ p hp hn hmass hsym r C hu)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)


local notation "H" => Lp ℂ 2 μ
local notation "L" => calculus μ p hp hn hmass hsym r C hu hc hCK
local notation "P" => HeatComplexEvolution.evolution μ p hp hn hmass hsym r C hu

/-- The actual original complex heat derivative, from the same bounded-resolvent calculus. -/
def derivative (t : ℝ) : H →L[ℂ] H := L (HeatMultiplierDerivative.derivative t)

/-- The exact original operator family is differentiable in operator norm at every positive time. -/
theorem hasDerivAt_evolution (t : ℝ) (ht : 0 < t) : HasDerivAt P
    (derivative μ p hp hn hmass hsym r C hu hc hCK t) t := by
  have hd := (L).hasFDerivAt.comp_hasDerivAt t (HeatMultiplierDerivative.hasDerivAt_phi t ht)
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with a ha
  exact HeatResolventReconstruction.evolution_eq_candidate
    μ p hp hn hmass hsym r C hu hc hCK a ha.le

/-- The derivative is continuous in actual operator norm on the positive-time domain. -/
theorem continuousOn_derivative :
    ContinuousOn (derivative μ p hp hn hmass hsym r C hu hc hCK) (Ioi (0 : ℝ)) :=
  (L).continuous.comp_continuousOn HeatMultiplierDerivative.continuousOn_derivative

/-- Actual heat derivatives have operator norm at most 1/t, with no spectral upper bound. -/
theorem norm_derivative_le (t : ℝ) (ht : 0 < t) :
    ‖derivative μ p hp hn hmass hsym r C hu hc hCK t‖ ≤ t⁻¹ :=
  (norm_calculus_le μ p hp hn hmass hsym r C hu hc hCK _).trans
    (HeatMultiplierDerivative.norm_derivative_le t ht)

include hc hCK in
/-- The original operator family is genuinely C¹ in operator norm on positive times. -/
theorem contDiffOn_evolution : ContDiffOn ℝ 1 P (Ioi (0 : ℝ)) := by
  apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi 0)).mpr
  refine ⟨fun t ht ↦ (hasDerivAt_evolution μ p hp hn hmass hsym r C hu hc hCK
    t ht).differentiableAt.differentiableWithinAt, ?_⟩
  apply (continuousOn_derivative μ p hp hn hmass hsym r C hu hc hCK).congr
  intro t ht
  exact (hasDerivAt_evolution μ p hp hn hmass hsym r C hu hc hCK t ht).hasDerivWithinAt.derivWithin
    ((uniqueDiffOn_Ioi 0) t ht)

/-- Applying the genuine original complex operator derivative gives the actual vector derivative. -/
theorem hasDerivAt_evolution_apply (t : ℝ) (ht : 0 < t) (f : H) :
    HasDerivAt (fun a : ℝ ↦ P a f)
      (derivative μ p hp hn hmass hsym r C hu hc hCK t f) t := by
  exact ((ContinuousLinearMap.apply ℂ H f).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_evolution μ p hp hn hmass hsym r C hu hc hCK t ht)

/-- Literal original real heat vectors have the real part of this same actual derivative. -/
theorem hasDerivAt_real_evolution_apply (t : ℝ) (ht : 0 < t) (f : Lp ℝ 2 μ) :
    HasDerivAt (fun a : ℝ ↦ HeatL2Decay.evolution μ p hp hn hmass hsym r C hu a f)
      (HeatResolventComplexification.realPart μ
        (derivative μ p hp hn hmass hsym r C hu hc hCK t
          (HeatResolventComplexification.ofReal μ f))) t := by
  have hd := (HeatResolventComplexification.realPart μ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_evolution_apply μ p hp hn hmass hsym r C hu hc hCK t ht
      (HeatResolventComplexification.ofReal μ f))
  simpa only [Function.comp_def, HeatComplexEvolution.evolution_ofReal,
    HeatResolventComplexification.realPart_ofReal] using hd

end BCCK.HeatOperatorDerivative
