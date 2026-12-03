module

public import PAM.OrderedWienerTensor
public import PAM.OrderedWienerLinear
public import PAM.IsometricCompletionTransport
public import PAM.OrderedWienerFirst

/-!
# Deterministic fixed-slot tensor completion and its actual ordered integral

The domain is the covariance-null quotient/completion of the deterministic
coordinate tensors on fixed chronological slots. Its integral is constructed
from the actual words by their proved Gram identity. This is not yet the full
deterministic simplex domain: different time grids and density remain separate.
-/

@[expose] public section

open MeasureTheory UniformSpace
open scoped NNReal BigOperators Topology

noncomputable section

namespace PAM.OrderedWienerFixedGrid

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)
variable (a b : ℕ → ℝ≥0) (hab : ∀ i, a i ≤ b i)
  (hsep : ∀ i j, i < j → b i ≤ a j)

/-- The actual unsymmetrized deterministic tensor of one chronological rectangle. -/
def rectangle (n : ℕ) (y : ℕ → V) :
    OrderedWienerTensor.HilbertPower (OrderedWienerFirst.Domain G N) n :=
  OrderedWienerTensor.pureHilbert _ (fun i : Fin n ↦
    OrderedWienerFirst.cutoff G N (a i) (b i) (y i))

omit [μ.IsComplete] in
include hab in
/-- Deterministic tensor pairing is the original signed covariance product. -/
theorem inner_rectangle (n : ℕ) (y z : ℕ → V) :
    inner ℝ (rectangle G N a b n y) (rectangle G N a b n z) =
      OrderedWienerLinear.gram N a b n y z := by
  rw [rectangle, rectangle, OrderedWienerTensor.inner_pureHilbert]
  simp only [OrderedWienerFirst.inner_cutoff_same G N _ _ (hab _)]
  exact Fin.prod_univ_eq_prod_range
    (fun i ↦ ((b i : ℝ) - a i) * N.covariance (y i) (z i)) n

/-- The deterministic coordinate tensor map, prior to null identification. -/
def rawTensor (n : ℕ) : ((ℕ → V) →₀ ℝ) →ₗ[ℝ]
    OrderedWienerTensor.HilbertPower (OrderedWienerFirst.Domain G N) n :=
  Finsupp.linearCombination ℝ (rectangle G N a b n)

omit [μ.IsComplete] in
include hab in
/-- Exact deterministic Gram identity for arbitrary finite coordinate combinations. -/
theorem inner_rawTensor (n : ℕ) (c d : (ℕ → V) →₀ ℝ) :
    inner ℝ (rawTensor G N a b n c) (rawTensor G N a b n d) =
      c.sum (fun y u ↦ d.sum (fun z v ↦ u * v * OrderedWienerLinear.gram N a b n y z)) := by
  simp only [rawTensor, Finsupp.linearCombination_apply, Finsupp.sum_inner,
    Finsupp.inner_sum, real_inner_smul_left, real_inner_smul_right,
    inner_rectangle G N a b hab]
  simp only [Finsupp.sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro z hz
  ring

/-- Equality of actual stochastic and deterministic norms is a theorem about
finite tensors, not a higher-integral isometry supplied as a premise. -/
theorem norm_rawIntegral (n : ℕ) (c : (ℕ → V) →₀ ℝ) :
    ‖OrderedWienerLinear.rawIntegral N a b hab hsep n c‖ = ‖rawTensor G N a b n c‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    OrderedWienerLinear.inner_rawIntegral, inner_rawTensor G N a b hab]

/-- The deterministic tensor-induced null quotient, without choosing stochastic representatives. -/
abbrev NullQuotient (n : ℕ) := SimpleIntegralCompletion.NullQuotient (rawTensor G N a b n)

/-- Completion in the original deterministic tensor norm on these fixed slots. -/
abbrev Domain (n : ℕ) := SimpleIntegralCompletion.Completed (rawTensor G N a b n)

/-- Actual isometric integral on the deterministic fixed-slot completion. -/
def integral (n : ℕ) : Domain G N a b n →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  IsometricCompletionTransport.completed (rawTensor G N a b n)
    (OrderedWienerLinear.rawIntegral N a b hab hsep n)
    (norm_rawIntegral G N a b hab hsep n)

/-- Its deterministic realization in the full Hilbert tensor power. -/
def tensor (n : ℕ) : Domain G N a b n →ₗᵢ[ℝ]
    OrderedWienerTensor.HilbertPower (OrderedWienerFirst.Domain G N) n :=
  SimpleIntegralCompletion.integral (rawTensor G N a b n)

/-- Exact covariance-null well-definedness between deterministic finite tensor
presentations and the genuine finite stochastic integrals. -/
theorem rawTensor_eq_iff (n : ℕ) (c d : (ℕ → V) →₀ ℝ) :
    rawTensor G N a b n c = rawTensor G N a b n d ↔
      OrderedWienerLinear.rawIntegral N a b hab hsep n c =
        OrderedWienerLinear.rawIntegral N a b hab hsep n d := by
  have h := IsometricCompletionTransport.mk_eq_mk_iff (rawTensor G N a b n)
    (OrderedWienerLinear.rawIntegral N a b hab hsep n)
    (norm_rawIntegral G N a b hab hsep n) c d
  exact (SimpleIntegralCompletion.mk_eq_mk_iff (rawTensor G N a b n) c d).symm.trans h

/-- Agreement of the completed integral with every finite actual rectangle combination. -/
theorem integral_mk (n : ℕ) (c : (ℕ → V) →₀ ℝ) :
    integral G N a b hab hsep n
      ((SeparationQuotient.mk c : NullQuotient G N a b n) : Domain G N a b n) =
      OrderedWienerLinear.rawIntegral N a b hab hsep n c :=
  IsometricCompletionTransport.completed_mk _ _ _ c

/-- The completed map has the actual deterministic tensor isometry. -/
theorem inner_integral (n : ℕ) (h k : Domain G N a b n) :
    inner ℝ (integral G N a b hab hsep n h) (integral G N a b hab hsep n k) =
      inner ℝ (tensor G N a b n h) (tensor G N a b n k) := by
  simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← map_add, (integral G N a b hab hsep n).norm_map, (tensor G N a b n).norm_map]

omit [μ.IsComplete] in
/-- The domain realizes precisely the closed deterministic fixed-slot tensor span. -/
theorem range_tensor (n : ℕ) :
    Set.range (tensor G N a b n) = closure (Set.range (rawTensor G N a b n)) := by
  exact IsometricCompletionTransport.range_completed (rawTensor G N a b n)
    (rawTensor G N a b n) (fun _ ↦ rfl)

end PAM.OrderedWienerFixedGrid
