module

public import PAM.OrderedWienerDomainHilbert
public import PAM.ScalarTensorLp
public import PAM.TensorLpIndicator
public import PAM.CompletedTensorMap
public import PAM.L2FubiniTime

/-!
# Actual random realization of deterministic prior-kernel spatial coefficients

This map uses the constructed earlier ordered integral and the proved
scalar/spatial tensor realization. Its pointwise and time-product transports
are actual isometries, not assumptions in a creation or chaos theorem.
-/

@[expose] public section

open MeasureTheory UniformSpace
open scoped NNReal TensorProduct ENNReal

noncomputable section

namespace PAM.OrderedWienerCoefficient

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Spatial covariance tensor values with an earlier deterministic ordered kernel. -/
abbrev Value (n : ℕ) := Completion
  (SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N) ⊗[ℝ]
    OrderedWienerCompletion.Hilbert G N n)

/-- The actual earlier integral acts on the prior-kernel factor before completion. -/
def raw (n : ℕ) :
    (SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N) ⊗[ℝ]
      OrderedWienerCompletion.Hilbert G N n) →ₗᵢ[ℝ]
    (SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N) ⊗[ℝ]
      Lp ℝ 2 μ) :=
  TensorProduct.mapIsometry (LinearIsometry.id : SpatialCovarianceHilbert.Hilbert
    (SpatialCovarianceHilbert.ofGraphNoise G N) →ₗᵢ[ℝ] _) (OrderedWienerCompletion.hilbertIntegral G N n)

set_option maxHeartbeats 800000 in
/-- Random coefficient realization, retaining the original spatial covariance norm. -/
def realize (n : ℕ) : Value G N n →ₗᵢ[ℝ]
    Lp (SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N)) 2 μ :=
  (ScalarTensorLp.realize μ).comp
    (CompletedTensorMap.map (LinearIsometry.id : SpatialCovarianceHilbert.Hilbert
      (SpatialCovarianceHilbert.ofGraphNoise G N) →ₗᵢ[ℝ] _)
      (OrderedWienerCompletion.hilbertIntegral G N n))

set_option maxHeartbeats 800000 in
/-- A pure spatial/prior-kernel tensor realizes the actual earlier integral times its vector. -/
theorem realize_tmul (n : ℕ)
    (v : SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N))
    (h : OrderedWienerCompletion.Hilbert G N n) :
    realize G N n ((v ⊗ₜ[ℝ] h : _ ⊗[ℝ] _) : Value G N n) =
      ScalarTensorLp.row μ v (OrderedWienerCompletion.hilbertIntegral G N n h) := by
  change ScalarTensorLp.realize μ
    (CompletedTensorMap.map (LinearIsometry.id : SpatialCovarianceHilbert.Hilbert
      (SpatialCovarianceHilbert.ofGraphNoise G N) →ₗᵢ[ℝ] _)
      (OrderedWienerCompletion.hilbertIntegral G N n)
      ((v ⊗ₜ[ℝ] h : _ ⊗[ℝ] _) : Value G N n)) = _
  rw [CompletedTensorMap.map_tmul]
  exact ScalarTensorLp.realize_tmul μ v _

/-- The literal almost-everywhere coefficient is the earlier integral times the original vector. -/
theorem realize_tmul_ae_eq (n : ℕ)
    (v : SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N))
    (h : OrderedWienerCompletion.Hilbert G N n) :
    realize G N n ((v ⊗ₜ[ℝ] h : _ ⊗[ℝ] _) : Value G N n) =ᵐ[μ]
      (fun ω ↦ OrderedWienerCompletion.hilbertIntegral G N n h ω • v) := by
  rw [realize_tmul]
  exact ScalarTensorLp.row_ae_eq μ v _

set_option maxHeartbeats 800000 in
/-- Time-product realization of an actual deterministic tensor coefficient row. -/
def product (n : ℕ) : Lp (Value G N n) 2 HilbertStepEnergy.timeMeasure →ₗᵢ[ℝ]
    Lp (SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N)) 2
      (HilbertStepEnergy.timeMeasure.prod μ) := by
  have := N.gaussian.isProbabilityMeasure
  exact (L2Fubini.uncurry
    (E := SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N))
    HilbertStepEnergy.timeMeasure μ).comp
    (TensorCompletion.mapLp (E := Value G N n)
      (F := Lp (SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N)) 2 μ)
      HilbertStepEnergy.timeMeasure (realize G N n))

set_option maxHeartbeats 800000 in
/-- A finite deterministic time row has its literal scalar-time/random-coefficient product. -/
theorem product_indicator (n : ℕ) (a b : ℝ≥0) (v : Value G N n) :
    product G N n (indicatorConstLp 2 (measurableSet_Ioc (a := a) (b := b))
      (by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top) v) =
      L2Fubini.row HilbertStepEnergy.timeMeasure μ (realize G N n v)
        (indicatorConstLp 2 (measurableSet_Ioc (a := a) (b := b))
          (by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top) (1 : ℝ)) := by
  have := N.gaussian.isProbabilityMeasure
  change L2Fubini.uncurry HilbertStepEnergy.timeMeasure μ
    (TensorCompletion.mapLp HilbertStepEnergy.timeMeasure (realize G N n)
      (indicatorConstLp 2 _ _ v)) = _
  rw [TensorCompletion.mapLp_indicator]
  rw [← ScalarTensorLp.row_indicator HilbertStepEnergy.timeMeasure
    (measurableSet_Ioc (a := a) (b := b))
    (by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
    (realize G N n v)]
  exact L2Fubini.uncurry_row HilbertStepEnergy.timeMeasure μ _ _

end PAM.OrderedWienerCoefficient
