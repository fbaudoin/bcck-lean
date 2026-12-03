module

public import PAM.OrderedWienerRectanglePairing
public import PAM.OrderedWienerFixedGrid

/-!
# A single deterministic ordered-rectangle completion over arbitrary time grids

Finite tensors are defined in the actual deterministic Hilbert tensor power.
The original noise products have the same pairings, as proved by common
refinement. Thus covariance-null descent and completion are constructed without
postulating a multiple-integral isometry. Identifying this closed rectangle
space with the full simplex-supported tensor space, symmetrizing it, and
identifying literal heat kernels are separate obligations.
-/

@[expose] public section

open MeasureTheory UniformSpace Set
open scoped NNReal BigOperators Topology

noncomputable section

namespace PAM.OrderedWienerCompletion

/-- Actual chronological interval/coordinate data. The unused infinite tail is
presentation data and disappears in the deterministic covariance-null quotient. -/
structure Rectangle (V : Type*) where
  left : ℕ → ℝ≥0
  right : ℕ → ℝ≥0
  site : ℕ → V
  ordered : ∀ i, left i ≤ right i
  separated : ∀ i j, i < j → right i ≤ left j

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The deterministic coordinate tensor on an arbitrary chronological rectangle. -/
def rectangleTensor (n : ℕ) (r : Rectangle V) :
    OrderedWienerTensor.HilbertPower (OrderedWienerFirst.Domain G N) n :=
  OrderedWienerFixedGrid.rectangle G N r.left r.right n r.site

/-- The genuine L² product of increments on an arbitrary chronological rectangle. -/
def rectangleIntegral (n : ℕ) (r : Rectangle V) : Lp ℝ 2 μ :=
  OrderedWienerLinear.wordLp N r.left r.right r.ordered r.separated n r.site

/-- Arbitrary-grid rectangle pairings equal their independently defined
unsymmetrized deterministic tensor pairings. -/
theorem inner_rectangleIntegral (n : ℕ) (r s : Rectangle V) :
    inner ℝ (rectangleIntegral N n r) (rectangleIntegral N n s) =
      inner ℝ (rectangleTensor G N n r) (rectangleTensor G N n s) := by
  rw [L2Pairing.inner_eq_integral_mul]
  have hw : (∫ ω, rectangleIntegral N n r ω * rectangleIntegral N n s ω ∂μ) =
      ∫ ω, OrderedWienerRectangles.word N r.left r.right r.site n ω *
        OrderedWienerRectangles.word N s.left s.right s.site n ω ∂μ := by
    apply integral_congr_ae
    filter_upwards [OrderedWienerLinear.wordLp_ae_eq N r.left r.right r.ordered
      r.separated n r.site, OrderedWienerLinear.wordLp_ae_eq N s.left s.right s.ordered
      s.separated n s.site] with ω hr hs
    exact congrArg₂ (· * ·) hr hs
  rw [hw, OrderedWienerRectanglePairing.integral_word_mul]
  · unfold rectangleTensor OrderedWienerFixedGrid.rectangle
    rw [OrderedWienerTensor.inner_pureHilbert]
    simp only [OrderedWienerFirst.inner_cutoff]
  · exact fun i _ ↦ r.ordered i
  · exact fun i _ ↦ s.ordered i
  · exact fun i j hij _ ↦ r.separated i j hij
  · exact fun i j hij _ ↦ s.separated i j hij

/-- All finite deterministic rectangle presentations, allowing independent time grids. -/
def rawTensor (n : ℕ) : (Rectangle V →₀ ℝ) →ₗ[ℝ]
    OrderedWienerTensor.HilbertPower (OrderedWienerFirst.Domain G N) n :=
  Finsupp.linearCombination ℝ (rectangleTensor G N n)

/-- Their finite actual ordered-noise integrals. -/
def rawIntegral (n : ℕ) : (Rectangle V →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 μ :=
  Finsupp.linearCombination ℝ (rectangleIntegral N n)

/-- Finite arbitrary-grid pairings agree, including cross terms and cancellations. -/
theorem inner_rawIntegral (n : ℕ) (c d : Rectangle V →₀ ℝ) :
    inner ℝ (rawIntegral N n c) (rawIntegral N n d) =
      inner ℝ (rawTensor G N n c) (rawTensor G N n d) := by
  simp only [rawIntegral, rawTensor, Finsupp.linearCombination_apply,
    Finsupp.sum_inner, Finsupp.inner_sum, real_inner_smul_left, real_inner_smul_right,
    inner_rectangleIntegral G N]

/-- The higher-integral norm identity is proved on deterministic finite data. -/
theorem norm_rawIntegral (n : ℕ) (c : Rectangle V →₀ ℝ) :
    ‖rawIntegral N n c‖ = ‖rawTensor G N n c‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_rawIntegral G N]

/-- The deterministic covariance-null quotient of arbitrary-grid ordered rectangles. -/
abbrev NullQuotient (n : ℕ) := SimpleIntegralCompletion.NullQuotient (rawTensor G N n)

/-- The deterministic Hilbert-norm completion, not a renaming of Picard terms. -/
abbrev Domain (n : ℕ) := SimpleIntegralCompletion.Completed (rawTensor G N n)

/-- The actual ordered integral extended from original noise increments. -/
def integral (n : ℕ) : Domain G N n →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  IsometricCompletionTransport.completed (rawTensor G N n) (rawIntegral N n)
    (norm_rawIntegral G N n)

/-- The independently defined realization in the deterministic Hilbert tensor power. -/
def tensor (n : ℕ) : Domain G N n →ₗᵢ[ℝ]
    OrderedWienerTensor.HilbertPower (OrderedWienerFirst.Domain G N) n :=
  SimpleIntegralCompletion.integral (rawTensor G N n)

/-- Exactly the deterministic covariance-null equivalence, across arbitrary grids. -/
theorem rawTensor_eq_iff (n : ℕ) (c d : Rectangle V →₀ ℝ) :
    rawTensor G N n c = rawTensor G N n d ↔ rawIntegral N n c = rawIntegral N n d := by
  exact (SimpleIntegralCompletion.mk_eq_mk_iff (rawTensor G N n) c d).symm.trans
    (IsometricCompletionTransport.mk_eq_mk_iff (rawTensor G N n) (rawIntegral N n)
      (norm_rawIntegral G N n) c d)

/-- Agreement with every finite combination of actual original rectangle integrals. -/
theorem integral_mk (n : ℕ) (c : Rectangle V →₀ ℝ) :
    integral G N n ((SeparationQuotient.mk c : NullQuotient G N n) : Domain G N n) =
      rawIntegral N n c := IsometricCompletionTransport.completed_mk _ _ _ c

/-- Exact pairing on the single completed arbitrary-grid domain. -/
theorem inner_integral (n : ℕ) (h k : Domain G N n) :
    inner ℝ (integral G N n h) (integral G N n k) =
      inner ℝ (tensor G N n h) (tensor G N n k) := by
  simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← map_add, (integral G N n).norm_map, (tensor G N n).norm_map]

omit [μ.IsComplete] in
/-- The realized domain is exactly the closed span of deterministic ordered rectangles. -/
theorem range_tensor (n : ℕ) :
    Set.range (tensor G N n) = closure (Set.range (rawTensor G N n)) :=
  IsometricCompletionTransport.range_completed (rawTensor G N n) (rawTensor G N n)
    (fun _ ↦ rfl)

end PAM.OrderedWienerCompletion
