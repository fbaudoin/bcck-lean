module

public import BCCK.SemigroupGeneratorSymmetry
public import BCCK.HeatKernelOperatorSymmetry

/-! # Original source semigroup/generator data imply literal heat-kernel symmetry

The source semigroup is supplied on nonnegative times. Its real-time extension
is prescribed by nonnegative truncation, hence is identity at negative times
when the original zero operator is identity. All continuity/semigroup premises
of the generic unbounded-generator argument are derived from the original
nonnegative-time data. Original Ahlfors bounds supply every spatial measure
premise of the kernel uniqueness step. No kernel symmetry is assumed.
-/

@[expose] public section
open MeasureTheory Set
open scoped Topology NNReal ENNReal
noncomputable section

namespace BCCK.SourceSemigroupKernelSymmetry

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Prescribed real-time extension of the given nonnegative-time semigroup. -/
def extend (Q : ℝ≥0 → H →L[ℝ] H) (t : ℝ) : H →L[ℝ] H := Q t.toNNReal

/-- Actual nonnegative times retain their original operators exactly. -/
@[simp] theorem extend_coe (Q : ℝ≥0 → H →L[ℝ] H) (t : ℝ≥0) : extend Q t = Q t := by
  simp only [extend, Real.toNNReal_coe]

/-- No stronger real-time continuity is imposed on the original source orbits. -/
theorem continuous_extend (Q : ℝ≥0 → H →L[ℝ] H)
    (hc : ∀ f : H, Continuous (fun t : ℝ≥0 ↦ Q t f)) (f : H) :
    Continuous (fun t : ℝ ↦ extend Q t f) := (hc f).comp continuous_real_toNNReal

/-- The extended operators obey the required semigroup identity at all nonnegative real times. -/
theorem extend_comp (Q : ℝ≥0 → H →L[ℝ] H)
    (hQ : ∀ s t : ℝ≥0, (Q s).comp (Q t) = Q (s + t))
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (extend Q s).comp (extend Q t) = extend Q (s + t) := by
  have he : s.toNNReal + t.toNNReal = (s + t).toNNReal := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_add, Real.coe_toNNReal s hs, Real.coe_toNNReal t ht,
      Real.coe_toNNReal (s + t) (add_nonneg hs ht)]
  exact (hQ s.toNNReal t.toNNReal).trans (congrArg Q he)

end BCCK.SourceSemigroupKernelSymmetry

namespace BCCK.SourceSemigroupKernelSymmetry

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Exact source-type original semigroup and selfadjoint generator contracts yield all-point symmetry. -/
theorem symmetric_of_ahlfors (μ : Measure X) (o : X) (dh c C : ℝ) (hc : 0 < c)
    (hlower : ∀ x : X, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (c * r ^ dh) ≤ μ (Metric.ball x r))
    (hupper : ∀ x : X, ∀ r : ℝ, 0 < r →
      μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ dh))
    (Q : ℝ≥0 → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hQ : ∀ s t : ℝ≥0, (Q s).comp (Q t) = Q (s + t))
    (hQzero : Q 0 = ContinuousLinearMap.id ℝ (Lp ℝ 2 μ))
    (hQc : ∀ f : Lp ℝ 2 μ, Continuous (fun t : ℝ≥0 ↦ Q t f))
    (A : Lp ℝ 2 μ →ₗ.[ℝ] Lp ℝ 2 μ) (hA : IsSelfAdjoint A)
    (hgen : ∀ f a : Lp ℝ 2 μ,
      HasDerivWithinAt (fun t : ℝ ↦ extend Q t f) a (Ici 0) 0 ↔ (f, a) ∈ A.graph)
    (p : ℝ≥0 → X → X → ℝ)
    (hpc : ∀ t > 0, Continuous (Function.uncurry (p t)))
    (hbound : ∀ t > 0, ∃ B : ℝ, ∀ x y, ‖p t x y‖ ≤ B)
    (hkernel : ∀ t > 0, ∀ f : Lp ℝ 2 μ,
      (Q t f : X → ℝ) =ᵐ[μ] (fun x ↦ ∫ y, p t x y * f y ∂μ)) :
    ∀ t > 0, ∀ x y, p t x y = p t y x := by
  have : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh C hupper
  have : SecondCountableTopology X :=
    AhlforsSeparability.secondCountable_of_ahlfors o dh c C hc hlower hupper
  have : Measure.IsOpenPosMeasure μ := HeatKernelPointwise.openPos_of_lower μ dh c hc hlower
  intro t ht
  obtain ⟨B, hB⟩ := hbound t ht
  have hself : IsSelfAdjoint (Q t) := by
    have hz : extend Q 0 = ContinuousLinearMap.id ℝ (Lp ℝ 2 μ) := by
      simpa only [extend, Real.toNNReal_zero] using hQzero
    have he := SemigroupGeneratorSymmetry.isSelfAdjoint (extend Q) (extend_comp Q hQ)
      A hgen (continuous_extend Q hQc) hz hA t t.coe_nonneg
    simpa only [extend_coe] using he
  exact HeatKernelOperatorSymmetry.symmetric μ
    (fun x r hr ↦ AhlforsMeasure.measure_ball_lt_top dh C hupper x r hr)
    (p t) (hpc t ht) B hB (Q t) (hkernel t ht)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hself)

end BCCK.SourceSemigroupKernelSymmetry
