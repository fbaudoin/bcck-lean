module

public import PAM.OrderedWienerCompletion

/-!
# A deterministic Hilbert realization of the ordered kernel completion

The original covariance-null completion is isometrically equivalent to the
closed image of its independently defined deterministic tensor map. The image
has the inherited Hilbert structure; the original domain norm is unchanged.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace PAM.OrderedWienerCompletion

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The closed deterministic tensor realization with its standard inherited Hilbert norm. -/
abbrev Hilbert (n : ℕ) := LinearMap.range (tensor G N n).toLinearMap

/-- Completeness comes from the original completed deterministic isometry. -/
instance completeSpace_hilbert (n : ℕ) : CompleteSpace (Hilbert G N n) :=
  (tensor G N n).isometry.isUniformInducing.isComplete_range.completeSpace_coe

/-- The original ordered covariance-null completion and its deterministic Hilbert image. -/
def hilbertEquiv (n : ℕ) : Domain G N n ≃ₗᵢ[ℝ] Hilbert G N n :=
  (tensor G N n).equivRange

/-- The Hilbert realization retains the independently defined original deterministic tensor. -/
theorem hilbertEquiv_val (n : ℕ) (h : Domain G N n) :
    (hilbertEquiv G N n h).val = tensor G N n h := rfl

variable [μ.IsComplete]

/-- The actual earlier integral on the equivalent deterministic Hilbert image. -/
def hilbertIntegral (n : ℕ) : Hilbert G N n →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  (integral G N n).comp (hilbertEquiv G N n).symm.toLinearIsometry

/-- Hilbert realization changes neither the null classes nor their actual original integrals. -/
theorem hilbertIntegral_equiv (n : ℕ) (h : Domain G N n) :
    hilbertIntegral G N n (hilbertEquiv G N n h) = integral G N n h := by
  change integral G N n ((hilbertEquiv G N n).symm (hilbertEquiv G N n h)) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

end PAM.OrderedWienerCompletion
