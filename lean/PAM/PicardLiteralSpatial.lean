module

public import PAM.PicardLiteralKernel
public import PAM.OrderedWienerPure
public import PAM.OrderedWienerDensity

/-!
# Actual spatial tensors of literal heat kernels

Coordinate tensors use the original covariance Hilbert quotient and its actual
completed tensor norm. Full target masses in the physical heat chain cancel
exactly against the inverse masses in the noise coordinate vectors. No Picard
or multiple-integral preimage defines these deterministic tensors.
-/

@[expose] public section

open MeasureTheory UniformSpace
open scoped NNReal BigOperators TensorProduct

noncomputable section

namespace PAM.PicardLiteralSpatial

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The original spatial covariance Hilbert space. -/
abbrev Spatial := SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N)

/-- The actual completed spatial tensor of original coordinate-noise vectors. -/
def atom (n : ℕ) (y : Fin n → V) : OrderedWienerTensor.HilbertPower (Spatial G N) n :=
  OrderedWienerTensor.pureHilbert _ (fun i ↦ CoordinateNoiseIntegral.vector G N (y i))

/-- Signed covariance products are the genuine pairings of spatial coordinate tensors. -/
theorem inner_atom (n : ℕ) (y z : Fin n → V) :
    inner ℝ (atom G N n y) (atom G N n z) = ∏ i, N.covariance (y i) (z i) := by
  rw [atom, atom, OrderedWienerTensor.inner_pureHilbert]
  simp only [CoordinateNoiseIntegral.inner_vector_vector]

/-- Actual coordinate-tensor energy includes every covariance-null direction. -/
theorem norm_atom_sq (n : ℕ) (y : Fin n → V) :
    ‖atom G N n y‖ ^ 2 = ∏ i, N.covariance (y i) (y i) := by
  rw [← real_inner_self_eq_norm_sq, inner_atom]

/-- The same tensor written with the actual physical delta vectors. -/
def deltaAtom (n : ℕ) (y : Fin n → V) : OrderedWienerTensor.HilbertPower (Spatial G N) n :=
  OrderedWienerTensor.pureHilbert _ (fun i ↦ SpatialCovarianceHilbert.embed
    (SpatialCovarianceHilbert.ofGraphNoise G N) (SpatialCovarianceHilbert.single _ (y i) 1))

/-- Full physical masses appear exactly once when replacing coordinate-noise
vectors by the original physical delta vectors. -/
theorem deltaAtom_eq_mass_smul (n : ℕ) (y : Fin n → V) :
    deltaAtom G N n y = (∏ i, G.mass (y i)) • atom G N n y := by
  have hm := (OrderedWienerTensor.pureMultilinear (Spatial G N) n).map_smul_univ
    (fun i ↦ G.mass (y i)) (fun i ↦ CoordinateNoiseIntegral.vector G N (y i))
  have he (i : Fin n) : SpatialCovarianceHilbert.embed
      (SpatialCovarianceHilbert.ofGraphNoise G N) (SpatialCovarianceHilbert.single _ (y i) 1) =
      G.mass (y i) • CoordinateNoiseIntegral.vector G N (y i) := by
    simpa only [one_mul] using OrderedWienerDensity.embed_single_eq_vector G N (y i) 1
  unfold deltaAtom atom OrderedWienerTensor.pureHilbert
  simp_rw [he]
  change OrderedWienerTensor.pure (Spatial G N)
      (fun i ↦ G.mass (y i) • CoordinateNoiseIntegral.vector G N (y i)) =
    (∏ i, G.mass (y i)) • OrderedWienerTensor.pure (Spatial G N)
      (fun i ↦ CoordinateNoiseIntegral.vector G N (y i)) at hm
  rw [hm]
  exact Completion.coe_smul _ _

/-- One actual literal ordered physical coordinate contribution. -/
def term (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) (y : Fin n → V)
    (s : Fin n → ℝ≥0) : OrderedWienerTensor.HilbertPower (Spatial G N) n :=
  PicardLiteralKernel.orderedPhysical G β f n t x y s • atom G N n y

/-- In the original physical delta coordinates, the same deterministic tensor
has exactly the manuscript q-chain coefficient, with no residual mass factors. -/
theorem term_eq_q_deltaAtom (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0)
    (x : V) (y : Fin n → V) (s : Fin n → ℝ≥0) :
    term G N β f n t x y s =
      PicardLiteralKernel.orderedQ G β f n t x y s • deltaAtom G N n y := by
  rw [term, PicardLiteralKernel.orderedPhysical_eq_mass_mul, deltaAtom_eq_mass_smul, smul_smul]
  congr 1
  ring

/-- Every literal spatial contribution has genuine strong time measurability,
without a topology or measurable structure on the vertex type. -/
theorem stronglyMeasurable_term (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0)
    (x : V) (y : Fin n → V) : StronglyMeasurable (term G N β f n t x y) :=
  (PicardLiteralKernel.stronglyMeasurable_orderedPhysical G β f n t x y).smul_const _

end PAM.PicardLiteralSpatial
