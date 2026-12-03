module

public import PAM.OrderedWienerCreation
public import PAM.TensorLpSurjective
public import PAM.FiniteHilbertGram

/-!
# Deterministic last-time rows for ordered Wiener kernels

An ordered rectangle is realized as a deterministic L² time row whose value
is the original spatial vector tensored with its earlier ordered kernel.
This supplies a literal recursive deterministic realization, independently of
the random Itô representation.
-/

@[expose] public section

open MeasureTheory UniformSpace Set
open scoped NNReal TensorProduct BigOperators Topology ENNReal

noncomputable section

namespace PAM.OrderedWienerRows

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The earlier slots as an element of the original deterministic null completion. -/
def prefixKernel (n : ℕ) (r : OrderedWienerCompletion.Rectangle V) :
    OrderedWienerCompletion.Domain G N n :=
  ((SeparationQuotient.mk (Finsupp.single r 1) :
    OrderedWienerCompletion.NullQuotient G N n) : OrderedWienerCompletion.Domain G N n)

omit [μ.IsComplete] in
/-- The earlier deterministic tensor is the literal coordinate rectangle tensor. -/
theorem tensor_prefix (n : ℕ) (r : OrderedWienerCompletion.Rectangle V) :
    OrderedWienerCompletion.tensor G N n (prefixKernel G N n r) =
      OrderedWienerCompletion.rectangleTensor G N n r := by
  unfold OrderedWienerCompletion.tensor prefixKernel
  erw [SimpleIntegralCompletion.integral_mk]
  change Finsupp.linearCombination ℝ (OrderedWienerCompletion.rectangleTensor G N n)
    (Finsupp.single r 1) = _
  exact (Finsupp.linearCombination_single _ _ _).trans (one_smul ℝ _)

/-- Its actual integral is exactly the original earlier increment word. -/
theorem integral_prefix (n : ℕ) (r : OrderedWienerCompletion.Rectangle V) :
    OrderedWienerCompletion.integral G N n (prefixKernel G N n r) =
      OrderedWienerCompletion.rectangleIntegral N n r := by
  unfold prefixKernel
  erw [OrderedWienerCompletion.integral_mk]
  simp only [OrderedWienerCompletion.rawIntegral, Finsupp.linearCombination_single, one_smul]

/-- The completed spatial/prior-kernel value space of the last deterministic time row. -/
abbrev Value (n : ℕ) := Completion
  (SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N) ⊗[ℝ]
    OrderedWienerCompletion.Hilbert G N n)

/-- Literal last-time row of an ordered rectangle, before symmetrization. -/
def step (n : ℕ) (r : OrderedWienerCompletion.Rectangle V) :
    Lp (Value G N n) 2 HilbertStepEnergy.timeMeasure :=
  indicatorConstLp 2 (measurableSet_Ioc (a := r.left n) (b := r.right n))
    (by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
    (((CoordinateNoiseIntegral.vector G N (r.site n) ⊗ₜ[ℝ]
      OrderedWienerCompletion.hilbertEquiv G N n (prefixKernel G N n r)) :
      SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N) ⊗[ℝ]
        OrderedWienerCompletion.Hilbert G N n) : Value G N n)

omit [μ.IsComplete] in
set_option maxHeartbeats 800000 in
/-- Deterministic last-time row pairing equals the full original rectangle tensor pairing. -/
theorem inner_step (n : ℕ) (r s : OrderedWienerCompletion.Rectangle V) :
    inner ℝ (step G N n r) (step G N n s) =
      inner ℝ (OrderedWienerCompletion.rectangleTensor G N (n + 1) r)
        (OrderedWienerCompletion.rectangleTensor G N (n + 1) s) := by
  unfold step
  rw [L2.inner_indicatorConstLp_indicatorConstLp _ _
    (by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
    (by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top), Completion.inner_coe,
    TensorProduct.inner_tmul, CoordinateNoiseIntegral.inner_vector_vector]
  have he : inner ℝ
      (OrderedWienerCompletion.hilbertEquiv G N n (prefixKernel G N n r))
      (OrderedWienerCompletion.hilbertEquiv G N n (prefixKernel G N n s)) =
        inner ℝ (OrderedWienerCompletion.rectangleTensor G N n r)
          (OrderedWienerCompletion.rectangleTensor G N n s) := by
    change inner ℝ (OrderedWienerCompletion.tensor G N n (prefixKernel G N n r))
      (OrderedWienerCompletion.tensor G N n (prefixKernel G N n s)) = _
    rw [tensor_prefix, tensor_prefix]
  rw [he]
  unfold OrderedWienerCompletion.rectangleTensor OrderedWienerFixedGrid.rectangle
  rw [OrderedWienerTensor.inner_pureHilbert, OrderedWienerTensor.inner_pureHilbert,
    Fin.prod_univ_castSucc]
  simp only [OrderedWienerFirst.inner_cutoff, Fin.val_castSucc, Fin.val_last,
    smul_eq_mul]
  ring

/-- Finite deterministic last-time row realization. -/
def raw (n : ℕ) : (OrderedWienerCompletion.Rectangle V →₀ ℝ) →ₗ[ℝ]
    Lp (Value G N n) 2 HilbertStepEnergy.timeMeasure :=
  Finsupp.linearCombination ℝ (step G N n)

omit [μ.IsComplete] in
/-- All finite last-row pairings agree with the independently defined tensors. -/
theorem inner_raw (n : ℕ) (c d : OrderedWienerCompletion.Rectangle V →₀ ℝ) :
    inner ℝ (raw G N n c) (raw G N n d) =
      inner ℝ (OrderedWienerCompletion.rawTensor G N (n + 1) c)
        (OrderedWienerCompletion.rawTensor G N (n + 1) d) := by
  exact FiniteHilbertGram.inner_linearCombination (step G N n)
    (OrderedWienerCompletion.rectangleTensor G N (n + 1)) (inner_step G N n) c d

omit [μ.IsComplete] in
set_option maxHeartbeats 800000 in
/-- The deterministic recursive row norm is proved before taking its completion. -/
theorem norm_raw (n : ℕ) (c : OrderedWienerCompletion.Rectangle V →₀ ℝ) :
    ‖raw G N n c‖ = ‖OrderedWienerCompletion.rawTensor G N (n + 1) c‖ := by
  exact FiniteHilbertGram.norm_eq _ _ (inner_raw G N n c c)

/-- Deterministic last-time realization on the whole ordered kernel completion. -/
def realize (n : ℕ) : OrderedWienerCompletion.Domain G N (n + 1) →ₗᵢ[ℝ]
    Lp (Value G N n) 2 HilbertStepEnergy.timeMeasure :=
  IsometricCompletionTransport.completed
    (H := Lp (Value G N n) 2 HilbertStepEnergy.timeMeasure)
    (OrderedWienerCompletion.rawTensor G N (n + 1))
    (raw G N n) (norm_raw G N n)

omit [μ.IsComplete] in
set_option maxHeartbeats 6400000 in
/-- The deterministic completed row realizes each original finite rectangle sum. -/
theorem realize_mk (n : ℕ) (c : OrderedWienerCompletion.Rectangle V →₀ ℝ) :
    realize G N n
      ((SeparationQuotient.mk c : OrderedWienerCompletion.NullQuotient G N (n + 1)) :
        OrderedWienerCompletion.Domain G N (n + 1)) = raw G N n c := by
  erw [realize, IsometricCompletionTransport.completed,
    LinearIsometry.fromCompletion_apply_coe]
  rfl

omit [μ.IsComplete] in
set_option maxHeartbeats 6400000 in
/-- Precisely the closed deterministic causal row image generated by rectangles. -/
theorem range_realize (n : ℕ) :
    Set.range (realize G N n) = closure (Set.range (raw G N n)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨h, rfl⟩
    refine Completion.induction_on h
      (isClosed_closure.preimage (realize G N n).continuous) ?_
    intro q
    obtain ⟨c, rfl⟩ := SeparationQuotient.surjective_mk q
    erw [realize_mk G N n c]
    exact subset_closure ⟨c, rfl⟩
  · apply closure_minimal
    · rintro _ ⟨c, rfl⟩
      exact ⟨((SeparationQuotient.mk c : OrderedWienerCompletion.NullQuotient G N (n + 1)) :
        OrderedWienerCompletion.Domain G N (n + 1)), realize_mk G N n c⟩
    · exact (realize G N n).isometry.isUniformInducing.isComplete_range.isClosed

end PAM.OrderedWienerRows
