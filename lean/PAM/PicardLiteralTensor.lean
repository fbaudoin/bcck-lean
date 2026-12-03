module

public import PAM.PicardLiteralSum
public import PAM.TensorTimePowerSurjective
public import PAM.OrderedWienerSymmetric
public import PAM.FiniteDiagonalBound

/-!
# Genuine deterministic tensor domains for literal ordered heat kernels

The spatially summed, literal ordered heat chain is lifted through the proved
deterministic tensor-time equivalence. Its definition uses neither a Picard
random variable nor an inverse stochastic integral. The symmetric tensor is
the original normalized average; identification of its multiple integral with
the Picard recursion is a separate obligation.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators

noncomputable section

namespace PAM.PicardLiteralTensor

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- A single original-coordinate heat-chain kernel in the full deterministic
time/spatial Hilbert tensor power, constructed by the deterministic equivalence. -/
def coordinate (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) (y : Fin n → V) :
    OrderedWienerTensor.HilbertPower (OrderedWienerFirst.Domain G N) n :=
  (TensorTimePower.equivalence (PicardLiteralSpatial.Spatial G N) n).symm
    (PicardLiteralLp.coordinateKernel G N β f n t x y)

/-- The literal spatially summed ordered heat chain in the actual full tensor
domain. No stochastic preimage is used. -/
def ordered (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) :
    OrderedWienerTensor.HilbertPower (OrderedWienerFirst.Domain G N) n :=
  (TensorTimePower.equivalence (PicardLiteralSpatial.Spatial G N) n).symm
    (PicardLiteralSum.kernel G N β f n t x)

/-- The constructed coordinate tensor realizes exactly its genuine finite-time
L² heat-chain kernel. -/
theorem realize_coordinate (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0)
    (x : V) (y : Fin n → V) :
    TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) n
      (coordinate G N β f n t x y) = PicardLiteralLp.coordinateKernel G N β f n t x y :=
  TensorTimePower.realize_equivalence_symm _ _ _

/-- The constructed full tensor realizes exactly the genuine spatial L² sum. -/
theorem realize_ordered (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) :
    TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) n
      (ordered G N β f n t x) = PicardLiteralSum.kernel G N β f n t x :=
  TensorTimePower.realize_equivalence_symm _ _ _

/-- Every coordinate tensor retains its actual physical heat-chain representative,
including all original masses and covariance-null directions. -/
theorem realize_coordinate_ae_eq (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0)
    (x : V) (y : Fin n → V) :
    TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) n
      (coordinate G N β f n t x y) =ᵐ[PicardLiteralLp.timeMeasure n]
        PicardLiteralSpatial.term G N β f n t x y := by
  rw [realize_coordinate]
  exact PicardLiteralLp.coordinateKernel_ae_eq G N β f n t x y

/-- With a finite diagonal bound, the actual full tensor retains the literal
pointwise unconditional spatial heat-chain series. -/
theorem realize_ordered_ae_eq (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded)
    (n : ℕ) (t : ℝ≥0) (x : V) :
    TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) n
      (ordered G N β f n t x) =ᵐ[PicardLiteralLp.timeMeasure n]
        PicardLiteralSum.value G N β f n t x := by
  rw [realize_ordered]
  exact PicardLiteralSum.kernel_ae_eq_value G N β L hL hd f n t x

/-- The deterministic tensor lift changes no coordinate-kernel norm. -/
theorem norm_coordinate (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0)
    (x : V) (y : Fin n → V) :
    ‖coordinate G N β f n t x y‖ = ‖PicardLiteralLp.coordinateKernel G N β f n t x y‖ :=
  (TensorTimePower.equivalence (PicardLiteralSpatial.Spatial G N) n).symm.norm_map _

/-- The full literal tensor has exactly the already constructed L² kernel norm. -/
theorem norm_ordered (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) :
    ‖ordered G N β f n t x‖ = ‖PicardLiteralSum.kernel G N β f n t x‖ :=
  (TensorTimePower.equivalence (PicardLiteralSpatial.Spatial G N) n).symm.norm_map _

/-- Literal original-coordinate heat chains converge absolutely in the actual
Hilbert tensor domain, under the existing finite covariance diagonal bound. -/
theorem summable_norm_coordinate (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded)
    (n : ℕ) (t : ℝ≥0) (x : V) :
    Summable (fun y : Fin n → V ↦ ‖coordinate G N β f n t x y‖) := by
  simpa only [norm_coordinate] using
    PicardLiteralSum.summable_norm_coordinateKernel G N β L hL hd f n t x

/-- Unconditional spatial convergence is preserved by the deterministic tensor
transport, so the actual ordered tensor is the sum of its original-coordinate tensors. -/
theorem hasSum_coordinate (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded)
    (n : ℕ) (t : ℝ≥0) (x : V) :
    HasSum (fun y : Fin n → V ↦ coordinate G N β f n t x y)
      (ordered G N β f n t x) :=
  ((TensorTimePower.equivalence
    (PicardLiteralSpatial.Spatial G N) n).symm.toLinearIsometry.toContinuousLinearMap).hasSum
      (PicardLiteralSum.hasSum_coordinateKernel G N β L hL hd f n t x)

/-- The original finite extended diagonal supremum itself suffices for
unconditional convergence in the full tensor domain. No real bound is added. -/
theorem hasSum_coordinate_of_diagonalBound_lt_top (β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) (n : ℕ) (t : ℝ≥0) (x : V) :
    HasSum (fun y : Fin n → V ↦ coordinate G N β f n t x y)
      (ordered G N β f n t x) :=
  hasSum_coordinate G N β (Covariance.diagonalBound N.covariance).toReal
    Covariance.toReal_diagonalBound_nonneg (Covariance.diag_le_toReal_diagonalBound hfin)
    f n t x

/-- Under the manuscript's finite extended diagonal condition, the tensor
realization is the literal original-mass spatial series at almost every time tuple. -/
theorem realize_ordered_ae_eq_of_diagonalBound_lt_top (β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) (n : ℕ) (t : ℝ≥0) (x : V) :
    TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) n
      (ordered G N β f n t x) =ᵐ[PicardLiteralLp.timeMeasure n]
        PicardLiteralSum.value G N β f n t x :=
  realize_ordered_ae_eq G N β (Covariance.diagonalBound N.covariance).toReal
    Covariance.toReal_diagonalBound_nonneg (Covariance.diag_le_toReal_diagonalBound hfin)
    f n t x

/-- The literal ordered tensor admits the exact original normalized symmetric
average in the full standard symmetric domain. -/
def symmetric (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) :
    OrderedWienerTensor.SymmetricPower (OrderedWienerFirst.Domain G N) n :=
  ⟨OrderedWienerTensor.average (OrderedWienerFirst.Domain G N) n
      (ordered G N β f n t x), OrderedWienerTensor.average_mem _ _⟩

/-- Symmetrization uses exactly the original deterministic average without
rescaling its tensor norm or inserting an extra factorial. -/
theorem symmetric_val (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) :
    (symmetric G N β f n t x).val =
      OrderedWienerTensor.average (OrderedWienerFirst.Domain G N) n
        (ordered G N β f n t x) := rfl

end PAM.PicardLiteralTensor
