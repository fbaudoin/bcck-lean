module

public import BCCK.ContinuousRectangleUniqueness
public import BCCK.HeatL2Operator

/-! # Literal symmetry of a continuous kernel from its actual operator pairing

The operator is on the original spatial L², and its a.e. action must be the
literal kernel integral on every L² test. Finite ball indicators are genuine
original L² classes. Their symmetric pairings determine all finite rectangle
averages, hence the continuous kernel everywhere. The source Dirichlet-form
construction of this operator and its symmetric pairing remains separate.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace BCCK.HeatKernelOperatorSymmetry

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  (K : X → X → ℝ) (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
  (hT : ∀ f : Lp ℝ 2 μ,
    (T f : X → ℝ) =ᵐ[μ] (fun x ↦ ∫ y, K x y * f y ∂μ))

include hT
/-- Actual L² indicator pairings equal literal rectangle averages of the kernel. -/
theorem indicator_pairing (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAf : μ A ≠ ∞) (hBf : μ B ≠ ∞) :
    inner ℝ (T (indicatorConstLp 2 hB hBf (1 : ℝ)))
        (indicatorConstLp 2 hA hAf (1 : ℝ)) =
      ∫ x in A, ∫ y in B, K x y ∂μ ∂μ := by
  let f : Lp ℝ 2 μ := indicatorConstLp 2 hB hBf (1 : ℝ)
  let g : Lp ℝ 2 μ := indicatorConstLp 2 hA hAf (1 : ℝ)
  have hf : (f : X → ℝ) =ᵐ[μ] B.indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn
  have hg : (g : X → ℝ) =ᵐ[μ] A.indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn
  have he (x : X) : (∫ y, K x y * f y ∂μ) = ∫ y in B, K x y ∂μ := by
    rw [← integral_indicator hB]
    apply integral_congr_ae
    filter_upwards [hf] with y hy
    rw [hy]
    by_cases hyB : y ∈ B <;> simp [hyB]
  change inner ℝ (T f) g = _
  rw [PAM.L2Pairing.inner_eq_integral_mul, ← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards [hT f, hg] with x hx hgx
  rw [hx, hgx, he]
  by_cases hxA : x ∈ A <;> simp [hxA]

end BCCK.HeatKernelOperatorSymmetry

namespace BCCK.HeatKernelOperatorSymmetry

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [SFinite μ]
  [Measure.IsOpenPosMeasure μ]

/-- A genuinely symmetric original L² kernel operator has a literally symmetric continuous kernel. -/
theorem symmetric
    (hfin : ∀ x : X, ∀ r : ℝ, 0 < r → μ (Metric.ball x r) < ∞)
    (K : X → X → ℝ) (hK : Continuous (Function.uncurry K))
    (C : ℝ) (hbound : ∀ x y, ‖K x y‖ ≤ C)
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hT : ∀ f : Lp ℝ 2 μ,
      (T f : X → ℝ) =ᵐ[μ] (fun x ↦ ∫ y, K x y * f y ∂μ))
    (hSym : ∀ f g : Lp ℝ 2 μ, inner ℝ (T f) g = inner ℝ f (T g)) :
    ∀ x y, K x y = K y x := by
  have hswap : Continuous (fun q : X × X ↦ K q.2 q.1) := hK.comp continuous_swap
  have he := ContinuousRectangleUniqueness.eq_of_integrals μ hfin
    (Function.uncurry K) (fun q : X × X ↦ K q.2 q.1) hK hswap C C
    (fun q ↦ hbound q.1 q.2) (fun q ↦ hbound q.2 q.1) ?_
  · intro x y
    exact congrFun he (x, y)
  · intro x y r s hr hs
    let A := Metric.ball x r
    let B := Metric.ball y s
    have hA : MeasurableSet A := measurableSet_ball
    have hB : MeasurableSet B := measurableSet_ball
    have hAf : μ A ≠ ∞ := (hfin x r hr).ne
    have hBf : μ B ≠ ∞ := (hfin y s hs).ne
    have hKi := ContinuousRectangleUniqueness.integrableOn_ball_product μ hfin
      (Function.uncurry K) hK C (fun q ↦ hbound q.1 q.2) x y r s hr hs
    have hSi := ContinuousRectangleUniqueness.integrableOn_ball_product μ hfin
      (fun q : X × X ↦ K q.2 q.1) hswap C (fun q ↦ hbound q.2 q.1) x y r s hr hs
    change (∫ q in A ×ˢ B, K q.1 q.2 ∂μ.prod μ) =
      ∫ q in A ×ˢ B, K q.2 q.1 ∂μ.prod μ
    change IntegrableOn (fun q : X × X ↦ K q.1 q.2) (A ×ˢ B) (μ.prod μ) at hKi
    change IntegrableOn (fun q : X × X ↦ K q.2 q.1) (A ×ˢ B) (μ.prod μ) at hSi
    rw [setIntegral_prod _ hKi, setIntegral_prod _ hSi]
    have hSr : Integrable (fun q : X × X ↦ K q.2 q.1)
        ((μ.restrict A).prod (μ.restrict B)) := by
      rwa [Measure.prod_restrict]
    dsimp only
    rw [integral_integral_swap (f := fun a b ↦ K b a) hSr]
    rw [← indicator_pairing μ K T hT A B hA hB hAf hBf,
      ← indicator_pairing μ K T hT B A hB hA hBf hAf]
    exact (hSym _ _).trans (real_inner_comm _ _)

end BCCK.HeatKernelOperatorSymmetry
