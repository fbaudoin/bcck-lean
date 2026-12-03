module

public import PAM.OrderedWienerFull

/-!
# Exact scalar compatibility at tensor order zero

The completed zeroth tensor power is precisely the real scalar space. Its
symmetric subspace therefore contains no additional elements, including when
the graph's vertex type is empty. The actual zeroth Wiener integral has exactly
the range of scalar constants in the original probability L² space.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace PAM.OrderedWienerFull

universe u

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every completed zeroth tensor is recovered from its scalar coefficient. -/
theorem embedScalar_scalar (h : OrderedWienerTensor.HilbertPower H 0) :
    embedScalar H (scalar H h) = h :=
  (scalar H).injective (scalar_coe H (scalar H h))

/-- The completed zeroth tensor coefficient attains every real scalar. -/
theorem scalar_surjective : Function.Surjective (scalar H) :=
  fun c ↦ ⟨embedScalar H c, scalar_coe H c⟩

/-- The actual scalar extractor is an isometric equivalence at order zero. -/
def scalarEquiv : OrderedWienerTensor.HilbertPower H 0 ≃ₗᵢ[ℝ] ℝ :=
  LinearIsometryEquiv.ofSurjective (scalar H) (scalar_surjective H)

/-- Every symmetric zeroth tensor is its literal scalar kernel. -/
theorem scalarKernel_scalar (h : OrderedWienerTensor.SymmetricPower H 0) :
    scalarKernel H (scalar H h.val) = h :=
  Subtype.ext (embedScalar_scalar H h.val)

/-- Scalar kernels exhaust the whole standard symmetric zeroth tensor power. -/
theorem scalarKernel_surjective : Function.Surjective (scalarKernel H) :=
  fun h ↦ ⟨scalar H h.val, scalarKernel_scalar H h⟩

/-- Two scalar kernels agree precisely when their original scalar coefficients agree. -/
theorem scalarKernel_eq_iff (c d : ℝ) : scalarKernel H c = scalarKernel H d ↔ c = d := by
  constructor
  · intro h
    have he := congrArg (fun k : OrderedWienerTensor.SymmetricPower H 0 ↦ scalar H k.val) h
    simpa only [scalarKernel, scalar_coe] using he
  · exact congrArg (scalarKernel H)

section Noise

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Every zeroth multiple integral has its literal constant representative. -/
theorem integral_zero_ae_eq
    (h : OrderedWienerTensor.SymmetricPower (OrderedWienerFirst.Domain G N) 0) :
    integral G N 0 h =ᵐ[μ] (fun _ ↦ scalar (OrderedWienerFirst.Domain G N) h.val) :=
  constant_ae_eq N _

/-- The whole zeroth multiple-integral range is exactly the original scalar constants. -/
theorem range_integral_zero : Set.range (integral G N 0) = Set.range (constant N) := by
  ext X
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨scalar (OrderedWienerFirst.Domain G N) h.val, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨scalarKernel (OrderedWienerFirst.Domain G N) c, integral_scalarKernel G N c⟩

end Noise

end PAM.OrderedWienerFull
