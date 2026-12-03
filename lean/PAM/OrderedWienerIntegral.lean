module

public import PAM.OrderedWienerCompletion
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PAM.OrderedWienerChronologicalTensor

/-!
# Factorial normalization on completed arbitrary-grid ordered-rectangle deterministic tensors

This extends the elementary permutation average to arbitrary covariance-null
finite combinations and their deterministic completion. The original tensor
norm is unchanged. The domain is the single arbitrary-grid completion; full
simplex density and literal heat-kernel identification remain separate obligations.
-/

@[expose] public section

open MeasureTheory UniformSpace
open scoped NNReal BigOperators Topology

noncomputable section

namespace PAM.OrderedWienerIntegral

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)


/-- Literal `1/n!` permutation average of an ordered coordinate tensor. -/
def rectangle (n : ℕ) (r : OrderedWienerCompletion.Rectangle V) :
    OrderedWienerTensor.HilbertPower (OrderedWienerFirst.Domain G N) n :=
  OrderedWienerTensor.sym _ (fun i : Fin n ↦
    OrderedWienerFirst.cutoff G N (r.left i) (r.right i) (r.site i))

omit [μ.IsComplete] in
/-- Chronology gives exact factorial pairing across arbitrary time grids. -/
theorem factorial_mul_inner_rectangle (n : ℕ)
    (r s : OrderedWienerCompletion.Rectangle V) :
    (Nat.factorial n : ℝ) * inner ℝ (rectangle G N n r) (rectangle G N n s) =
      inner ℝ (OrderedWienerCompletion.rectangleTensor G N n r)
        (OrderedWienerCompletion.rectangleTensor G N n s) := by
  unfold rectangle OrderedWienerCompletion.rectangleTensor OrderedWienerFixedGrid.rectangle
  rw [OrderedWienerChronologicalTensor.factorial_mul_inner_sym_cutoff G N
    (fun i : Fin n ↦ r.left i) (fun i ↦ r.right i)
    (fun i ↦ s.left i) (fun i ↦ s.right i) (fun i ↦ r.site i) (fun i ↦ s.site i)
    (fun i j hij ↦ r.separated i j hij) (fun i j hij ↦ s.separated i j hij),
    OrderedWienerTensor.inner_pureHilbert]

/-- The actual symmetrized finite tensor sum, allowing signed coefficients and cancellation. -/
def rawSym (n : ℕ) : (OrderedWienerCompletion.Rectangle V →₀ ℝ) →ₗ[ℝ]
    OrderedWienerTensor.HilbertPower (OrderedWienerFirst.Domain G N) n :=
  Finsupp.linearCombination ℝ (rectangle G N n)

omit [μ.IsComplete] in
/-- Factorial pairing holds for all finite coordinate presentations, including null combinations. -/
theorem factorial_mul_inner_rawSym (n : ℕ) (c d : OrderedWienerCompletion.Rectangle V →₀ ℝ) :
    (Nat.factorial n : ℝ) * inner ℝ (rawSym G N n c) (rawSym G N n d) =
      inner ℝ (OrderedWienerCompletion.rawTensor G N n c)
        (OrderedWienerCompletion.rawTensor G N n d) := by
  simp only [rawSym, OrderedWienerCompletion.rawTensor, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro y hy
  calc
    _ = c y * d z * ((Nat.factorial n : ℝ) *
        inner ℝ (rectangle G N n y) (rectangle G N n z)) := by ring
    _ = _ := by
      rw [factorial_mul_inner_rectangle G N]
      ring

/-- Multiplication by `sqrt(n!)` is only a transport device; `rawSym` retains
its literal deterministic Hilbert tensor norm. -/
def normalizedRaw (n : ℕ) : (OrderedWienerCompletion.Rectangle V →₀ ℝ) →ₗ[ℝ]
    OrderedWienerTensor.HilbertPower (OrderedWienerFirst.Domain G N) n :=
  Real.sqrt (Nat.factorial n : ℝ) • rawSym G N n

omit [μ.IsComplete] in
/-- The normalized finite symmetrization is a derived isometry. -/
theorem norm_normalizedRaw (n : ℕ) (c : OrderedWienerCompletion.Rectangle V →₀ ℝ) :
    ‖normalizedRaw G N n c‖ = ‖OrderedWienerCompletion.rawTensor G N n c‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [normalizedRaw, LinearMap.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  exact factorial_mul_inner_rawSym G N n c c

/-- Isometric extension of normalized finite symmetrization through the existing
unsymmetrized deterministic covariance-null quotient and completion. -/
def normalized (n : ℕ) : OrderedWienerCompletion.Domain G N n →ₗᵢ[ℝ]
    OrderedWienerTensor.HilbertPower (OrderedWienerFirst.Domain G N) n :=
  IsometricCompletionTransport.completed (OrderedWienerCompletion.rawTensor G N n)
    (normalizedRaw G N n) (norm_normalizedRaw G N n)

/-- The completed symmetric tensor, with the manuscript's unchanged tensor norm. -/
def tensor (n : ℕ) : OrderedWienerCompletion.Domain G N n →L[ℝ]
    OrderedWienerTensor.HilbertPower (OrderedWienerFirst.Domain G N) n :=
  (Real.sqrt (Nat.factorial n : ℝ))⁻¹ •
    (normalized G N n).toContinuousLinearMap

omit [μ.IsComplete] in
/-- The completed symmetrization extends each literal finite permutation average. -/
theorem tensor_mk (n : ℕ) (c : OrderedWienerCompletion.Rectangle V →₀ ℝ) :
    tensor G N n
      ((SeparationQuotient.mk c : OrderedWienerCompletion.NullQuotient G N n) :
        OrderedWienerCompletion.Domain G N n) = rawSym G N n c := by
  change (Real.sqrt (Nat.factorial n : ℝ))⁻¹ •
    normalized G N n
      ((SeparationQuotient.mk c : OrderedWienerCompletion.NullQuotient G N n) :
        OrderedWienerCompletion.Domain G N n) = _
  erw [normalized, IsometricCompletionTransport.completed_mk]
  simp only [normalizedRaw, LinearMap.smul_apply, smul_smul]
  rw [inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by positivity))), one_smul]

set_option maxHeartbeats 800000 in
/-- Every completed arbitrary-grid ordered-rectangle tensor has exactly the original `n!` stochastic energy. -/
theorem factorial_mul_norm_tensor_sq (n : ℕ)
    (h : OrderedWienerCompletion.Domain G N n) :
    (Nat.factorial n : ℝ) * ‖tensor G N n h‖ ^ 2 =
      ‖OrderedWienerCompletion.integral G N n h‖ ^ 2 := by
  have hp : 0 < (Nat.factorial n : ℝ) := by positivity
  change (Nat.factorial n : ℝ) * ‖(Real.sqrt (Nat.factorial n : ℝ))⁻¹ •
    normalized G N n h‖ ^ 2 = _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt hp.le, (normalized G N n).norm_map,
    (OrderedWienerCompletion.integral G N n).norm_map]
  field_simp

set_option maxHeartbeats 800000 in
/-- Exact bilinear `n!` normalization for every pair in the deterministic
arbitrary-grid ordered-rectangle completion, including signed cross covariance and null classes. -/
theorem factorial_mul_inner_tensor (n : ℕ)
    (h k : OrderedWienerCompletion.Domain G N n) :
    (Nat.factorial n : ℝ) * inner ℝ (tensor G N n h)
      (tensor G N n k) =
      inner ℝ (OrderedWienerCompletion.integral G N n h)
        (OrderedWienerCompletion.integral G N n k) := by
  have hn : inner ℝ (normalized G N n h)
      (normalized G N n k) =
      inner ℝ (OrderedWienerCompletion.integral G N n h)
        (OrderedWienerCompletion.integral G N n k) := by
    simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      ← map_add, (normalized G N n).norm_map,
      (OrderedWienerCompletion.integral G N n).norm_map]
  change (Nat.factorial n : ℝ) * inner ℝ
    ((Real.sqrt (Nat.factorial n : ℝ))⁻¹ • normalized G N n h)
    ((Real.sqrt (Nat.factorial n : ℝ))⁻¹ • normalized G N n k) = _
  have hf (z : ℝ) : (Nat.factorial n : ℝ) *
      ((Real.sqrt (Nat.factorial n : ℝ))⁻¹ *
        ((Real.sqrt (Nat.factorial n : ℝ))⁻¹ * z)) = z := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc (Nat.factorial n : ℝ)
      (Real.sqrt (Nat.factorial n : ℝ))⁻¹ (Real.sqrt (Nat.factorial n : ℝ))⁻¹,
      ← pow_two, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      mul_inv_cancel₀ (show (Nat.factorial n : ℝ) ≠ 0 by positivity), one_mul]
  rw [real_inner_smul_left, real_inner_smul_right, hf]
  exact hn

omit [μ.IsComplete] in
/-- Every finite symmetrized rectangle combination belongs to the standard
symmetric Hilbert tensor power. -/
theorem rawSym_mem_symmetric (n : ℕ) (c : OrderedWienerCompletion.Rectangle V →₀ ℝ) :
    rawSym G N n c ∈ OrderedWienerTensor.symmetricSubmodule (OrderedWienerFirst.Domain G N) n := by
  unfold rawSym
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  apply Submodule.sum_mem
  intro r hr
  apply Submodule.smul_mem
  exact OrderedWienerTensor.sym_mem _ _

omit [μ.IsComplete] in
/-- The completed deterministic realization remains symmetric by closedness,
without postulating chronological rectangle density in the full symmetric space. -/
theorem tensor_mem_symmetric (n : ℕ) (h : OrderedWienerCompletion.Domain G N n) :
    tensor G N n h ∈ OrderedWienerTensor.symmetricSubmodule (OrderedWienerFirst.Domain G N) n := by
  refine Completion.induction_on h
    ((OrderedWienerTensor.isClosed_symmetricSubmodule _ _).preimage
      (tensor G N n).continuous) ?_
  intro q
  obtain ⟨c, rfl⟩ := SeparationQuotient.surjective_mk q
  erw [tensor_mk]
  exact rawSym_mem_symmetric G N n c

/-- The actual completed symmetric tensor, valued in the standard symmetric
Hilbert tensor power rather than an abstractly renamed stochastic range. -/
def symmetricTensor (n : ℕ) : OrderedWienerCompletion.Domain G N n →L[ℝ]
    OrderedWienerTensor.SymmetricPower (OrderedWienerFirst.Domain G N) n :=
  (tensor G N n).codRestrict _ (tensor_mem_symmetric G N n)

end PAM.OrderedWienerIntegral
