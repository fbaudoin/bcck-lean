module

public import PAM.OrderedWienerCausalApproximation
public import PAM.OrderedWienerCoefficient

/-!
# Predictable compatibility of actual deterministic last-time rows

The independently constructed deterministic row realization, random tensor
coefficient realization and predictable Itô creation map agree. The equality is
proved on original chronological rectangles and then on their covariance-null
completion. In particular continuous causal sections give genuine predictable
integrands with their literal deterministic tensor rows, before any heat-kernel
or Picard identification.
-/

@[expose] public section

open MeasureTheory UniformSpace Set
open scoped NNReal TensorProduct BigOperators Topology ENNReal

noncomputable section

set_option maxHeartbeats 800000

namespace PAM.OrderedWienerCausalCompatibility

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Random realization of a literal deterministic rectangle row is precisely
the original predictable last-slot rectangle integrand. -/
theorem product_step (n : ℕ) (r : OrderedWienerCompletion.Rectangle V) :
    OrderedWienerCoefficient.product G N n (OrderedWienerRows.step G N n r) =
      (OrderedWienerCreation.step G N n r).val := by
  have := N.gaussian.isProbabilityMeasure
  let v := CoordinateNoiseIntegral.vector G N (r.site n)
  let h := OrderedWienerCompletion.hilbertEquiv G N n
    (OrderedWienerRows.prefixKernel G N n r)
  let i : Lp ℝ 2 HilbertStepEnergy.timeMeasure :=
    indicatorConstLp 2 (measurableSet_Ioc (a := r.left n) (b := r.right n))
      (by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top) 1
  have hcoeff : OrderedWienerCoefficient.realize G N n
      (((v ⊗ₜ[ℝ] h : _ ⊗[ℝ] _)) : OrderedWienerRows.Value G N n) =
      ScalarTensorLp.row μ v (OrderedWienerCompletion.rectangleIntegral N n r) :=
    (OrderedWienerCoefficient.realize_tmul G N n v h).trans
      (congrArg (ScalarTensorLp.row μ v)
        ((OrderedWienerCompletion.hilbertIntegral_equiv G N n
          (OrderedWienerRows.prefixKernel G N n r)).trans
            (OrderedWienerRows.integral_prefix G N n r)))
  refine (OrderedWienerCoefficient.product_indicator G N n (r.left n) (r.right n)
    (((v ⊗ₜ[ℝ] h : _ ⊗[ℝ] _)) : OrderedWienerRows.Value G N n)).trans ?_
  refine (congrArg (fun z ↦ L2Fubini.row HilbertStepEnergy.timeMeasure μ z i) hcoeff).trans ?_
  apply Lp.ext
  have hscalar := (Measure.quasiMeasurePreserving_fst
    (μ := HilbertStepEnergy.timeMeasure) (ν := μ)).ae_eq_comp
      (indicatorConstLp_coeFn (p := (2 : ℝ≥0∞))
        (hs := measurableSet_Ioc (a := r.left n) (b := r.right n))
        (hμs := by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
        (c := (1 : ℝ)))
  have hvector := (Measure.quasiMeasurePreserving_snd
    (μ := HilbertStepEnergy.timeMeasure) (ν := μ)).ae_eq_comp
      (ScalarTensorLp.row_ae_eq μ (CoordinateNoiseIntegral.vector G N (r.site n))
        (OrderedWienerCompletion.rectangleIntegral N n r))
  have hword := (Measure.quasiMeasurePreserving_snd
    (μ := HilbertStepEnergy.timeMeasure) (ν := μ)).ae_eq_comp
      (OrderedWienerLinear.wordLp_ae_eq N r.left r.right r.ordered r.separated n r.site)
  filter_upwards [L2Fubini.row_ae_eq HilbertStepEnergy.timeMeasure μ
    (ScalarTensorLp.row μ (CoordinateNoiseIntegral.vector G N (r.site n))
      (OrderedWienerCompletion.rectangleIntegral N n r))
    (indicatorConstLp 2 (measurableSet_Ioc (a := r.left n) (b := r.right n))
      (by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top) (1 : ℝ)),
    OrderedWienerCreation.step_ae_eq G N n r, hscalar, hvector, hword]
    with p hp hs ht hv hw
  simp only [Function.comp_apply] at ht hv hw
  change OrderedWienerCompletion.rectangleIntegral N n r p.2 = _ at hw
  rw [hp, hs, ht, hv, hw]
  by_cases h : p.1 ∈ Ioc (r.left n) (r.right n) <;> simp [h]

/-- The deterministic and predictable constructions agree on every original
finite chronological rectangle sum, including covariance-null cancellations. -/
theorem product_raw (n : ℕ) (c : OrderedWienerCompletion.Rectangle V →₀ ℝ) :
    OrderedWienerCoefficient.product G N n (OrderedWienerRows.raw G N n c) =
      (OrderedWienerCreation.raw G N n c).val := by
  classical
  simp only [OrderedWienerRows.raw, OrderedWienerCreation.raw,
    Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, product_step,
    Submodule.coe_sum, Submodule.coe_smul]

/-- On the entire actual deterministic completion, randomizing the last-time
row gives exactly the independently constructed predictable Itô integrand. -/
theorem product_realize (n : ℕ) (h : OrderedWienerCompletion.Domain G N (n + 1)) :
    OrderedWienerCoefficient.product G N n (OrderedWienerRows.realize G N n h) =
      (OrderedWienerCreation.lift G N n h).val := by
  refine Completion.induction_on h
    (isClosed_eq ((OrderedWienerCoefficient.product G N n).continuous.comp
      (OrderedWienerRows.realize G N n).continuous)
      (continuous_subtype_val.comp (OrderedWienerCreation.lift G N n).continuous)) ?_
  intro q
  obtain ⟨c, rfl⟩ := SeparationQuotient.surjective_mk q
  exact (congrArg (OrderedWienerCoefficient.product G N n)
    (OrderedWienerRows.realize_mk G N n c)).trans
      ((product_raw G N n c).trans
        (congrArg Subtype.val (OrderedWienerCreation.lift_mk G N n c)).symm)

/-- Every continuous deterministic causal section has an actual predictable
last-slot integrand with exactly its constructed tensor-valued time row. -/
theorem product_continuousKernel (n : ℕ) (T : ℝ≥0) (y : V)
    (f : ℝ≥0 → OrderedWienerCompletion.Domain G N n) (hf : Continuous f)
    (hpast : ∀ s, f s ∈ OrderedWienerCausal.Past G N n s) :
    OrderedWienerCoefficient.product G N n
      (OrderedWienerCausal.continuousRow G N n T y f hf) =
        (OrderedWienerCreation.lift G N n
          (OrderedWienerCausal.continuousKernel G N n T y f hf hpast)).val := by
  exact (congrArg (OrderedWienerCoefficient.product G N n)
    (OrderedWienerCausal.realize_continuousKernel G N n T y f hf hpast).symm).trans
      (product_realize G N n _)

/-- A continuous scalar weight preserves the exact deterministic-row and
predictable-creation compatibility, with its original coefficient unchanged. -/
theorem product_weightedKernel (n : ℕ) (T : ℝ≥0) (y : V)
    (w : ℝ≥0 → ℝ) (hw : Continuous w)
    (f : ℝ≥0 → OrderedWienerCompletion.Domain G N n) (hf : Continuous f)
    (hpast : ∀ s, f s ∈ OrderedWienerCausal.Past G N n s) :
    OrderedWienerCoefficient.product G N n
      (OrderedWienerCausal.continuousRow G N n T y (fun s ↦ w s • f s) (hw.smul hf)) =
        (OrderedWienerCreation.lift G N n
          (OrderedWienerCausal.weightedKernel G N n T y w hw f hf hpast)).val := by
  exact (congrArg (OrderedWienerCoefficient.product G N n)
    (OrderedWienerCausal.realize_weightedKernel G N n T y w hw f hf hpast).symm).trans
      (product_realize G N n _)

/-- The random realization of every deterministic completed last row belongs
to the original strongly predictable product-L² subspace. -/
theorem product_realize_mem_predictable (n : ℕ)
    (h : OrderedWienerCompletion.Domain G N (n + 1)) :
    OrderedWienerCoefficient.product G N n (OrderedWienerRows.realize G N n h) ∈
      lpMeas (SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N))
        ℝ (SpatialNoiseFiltration.completedNatural N.W N.measurable μ).predictable 2
          (HilbertStepEnergy.timeMeasure.prod μ) := by
  rw [product_realize G N n h]
  exact (OrderedWienerCreation.lift G N n h).property

/-- Continuous weighted causal sections admit a genuine predictable integrand
whose Itô integral is the next actual ordered integral. No compatibility or
integrability conclusion is supplied as an assumption. -/
theorem exists_weighted_predictable (n : ℕ) (T : ℝ≥0) (y : V)
    (w : ℝ≥0 → ℝ) (hw : Continuous w)
    (f : ℝ≥0 → OrderedWienerCompletion.Domain G N n) (hf : Continuous f)
    (hpast : ∀ s, f s ∈ OrderedWienerCausal.Past G N n s) :
    ∃ u : ElementaryPredictableLp.Target G N,
      u.val = OrderedWienerCoefficient.product G N n
        (OrderedWienerCausal.continuousRow G N n T y (fun s ↦ w s • f s) (hw.smul hf)) ∧
      FullPredictableIntegral.integral G N u = OrderedWienerCompletion.integral G N (n + 1)
        (OrderedWienerCausal.weightedKernel G N n T y w hw f hf hpast) := by
  exact ⟨OrderedWienerCreation.lift G N n
    (OrderedWienerCausal.weightedKernel G N n T y w hw f hf hpast),
      (product_weightedKernel G N n T y w hw f hf hpast).symm,
      OrderedWienerCreation.integral_lift G N n _⟩

end PAM.OrderedWienerCausalCompatibility
