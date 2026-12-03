module

public import PAM.OrderedWienerChronologicalDensity
public import PAM.OrderedWienerMultiple
public import PAM.OrderedWienerCompletionOrthogonality

/-!
# Full multiple Wiener integrals on the standard symmetric Hilbert powers

Positive orders use the proved chronological rectangle density and the actual
completed original-noise integral. Order zero is the separate scalar constant
map, so the construction includes empty vertex types without an additional
nonemptiness hypothesis. No density or isometry is supplied as a premise.
-/

@[expose] public section

open MeasureTheory UniformSpace
open scoped NNReal ENNReal Topology

noncomputable section

namespace PAM.OrderedWienerFull

universe u

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The original scalar algebraic zeroth tensor coefficient. -/
def scalarAlgebraic : OrderedWienerTensor.Power H 0 →ₗᵢ[ℝ] ℝ where
  __ := (ULift.moduleEquiv : ULift.{u} ℝ ≃ₗ[ℝ] ℝ).toLinearMap
  norm_map' _ := rfl

/-- Extracting the scalar coefficient from the actual zeroth Hilbert completion. -/
def scalar : OrderedWienerTensor.HilbertPower H 0 →ₗᵢ[ℝ] ℝ :=
  (scalarAlgebraic H).fromCompletion

/-- The canonical original scalar in the completed zeroth tensor power. -/
def embedScalar (c : ℝ) : OrderedWienerTensor.HilbertPower H 0 :=
  (Completion.toComplₗᵢ : OrderedWienerTensor.Power H 0 →ₗᵢ[ℝ]
    OrderedWienerTensor.HilbertPower H 0) (ULift.up c)

/-- The scalar extractor agrees with every original algebraic scalar. -/
theorem scalar_coe (c : ℝ) : scalar H (embedScalar H c) = c :=
  LinearIsometry.fromCompletion_apply_coe _ _

/-- Zeroth-order tensors are fixed by every permutation, even for empty H. -/
theorem mem_symmetric_zero (h : OrderedWienerTensor.HilbertPower H 0) :
    h ∈ OrderedWienerTensor.symmetricSubmodule H 0 := by
  intro p
  have hp : p = 1 := Subsingleton.elim _ _
  subst p
  exact OrderedWienerTensor.permute_one H h

/-- The literal scalar zeroth kernel in the standard symmetric power. -/
def scalarKernel (c : ℝ) : OrderedWienerTensor.SymmetricPower H 0 :=
  ⟨embedScalar H c, mem_symmetric_zero H _⟩

section Noise

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The actual scalar constant embedding into the original probability L² space. -/
def constant : ℝ →ₗᵢ[ℝ] Lp ℝ 2 μ := by
  have := N.gaussian.isProbabilityMeasure
  exact
    { __ := Lp.constₗ 2 μ ℝ
      norm_map' c := by
        change ‖Lp.const 2 μ c‖ = ‖c‖
        rw [Lp.norm_const' (μ := μ) (p := (2 : ℝ≥0∞)) c (by norm_num) (by norm_num)]
        simp }

omit [μ.IsComplete] in
/-- The scalar constant map has its literal almost-everywhere representative. -/
theorem constant_ae_eq (c : ℝ) : constant N c =ᵐ[μ] (fun _ ↦ c) := by
  have := N.gaussian.isProbabilityMeasure
  exact Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := μ) c

/-- The positive-order identity embedding into the previously constructed
symmetric range is now defined on the whole standard symmetric Hilbert space. -/
def toRange (n : ℕ) (hn : 0 < n) :
    OrderedWienerTensor.SymmetricPower (OrderedWienerFirst.Domain G N) n →ₗᵢ[ℝ]
      OrderedWienerMultiple.Range G N n where
  toFun h := ⟨h, by
    obtain ⟨k, hk⟩ := OrderedWienerChronologicalDensity.exists_ordered_preimage G N hn h
    exact ⟨k, Subtype.ext hk⟩⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  norm_map' _ := rfl

/-- The full positive-order multiple integral, constructed using the proved
density and the original increment integrals. -/
def integralPositive (n : ℕ) (hn : 0 < n) :
    OrderedWienerTensor.SymmetricPower (OrderedWienerFirst.Domain G N) n →L[ℝ] Lp ℝ 2 μ :=
  (OrderedWienerMultiple.multipleIntegral G N n).comp (toRange G N n hn).toContinuousLinearMap

set_option maxHeartbeats 800000 in
/-- The full positive-order map agrees with every original completed ordered integral. -/
theorem integralPositive_symmetricTensor (n : ℕ) (hn : 0 < n)
    (h : OrderedWienerCompletion.Domain G N n) :
    integralPositive G N n hn (OrderedWienerIntegral.symmetricTensor G N n h) =
      OrderedWienerCompletion.integral G N n h := by
  have he : toRange G N n hn (OrderedWienerIntegral.symmetricTensor G N n h) =
      OrderedWienerMultiple.equivalence G N n h := Subtype.ext rfl
  change OrderedWienerMultiple.multipleIntegral G N n
    (toRange G N n hn (OrderedWienerIntegral.symmetricTensor G N n h)) = _
  rw [he, OrderedWienerMultiple.multipleIntegral_equivalence]

/-- Exact n! energy on the whole positive-order standard symmetric tensor power. -/
theorem norm_integralPositive_sq (n : ℕ) (hn : 0 < n)
    (h : OrderedWienerTensor.SymmetricPower (OrderedWienerFirst.Domain G N) n) :
    ‖integralPositive G N n hn h‖ ^ 2 = (Nat.factorial n : ℝ) * ‖h‖ ^ 2 :=
  OrderedWienerMultiple.norm_multipleIntegral_sq G N n (toRange G N n hn h)

/-- The all-order multiple integral with a genuine separate scalar zeroth term. -/
def integral : (n : ℕ) →
    OrderedWienerTensor.SymmetricPower (OrderedWienerFirst.Domain G N) n →L[ℝ] Lp ℝ 2 μ
  | 0 => (constant N).toContinuousLinearMap.comp
      ((scalar (OrderedWienerFirst.Domain G N)).toContinuousLinearMap.comp
        (OrderedWienerTensor.symmetricSubmodule (OrderedWienerFirst.Domain G N) 0).subtypeL)
  | n + 1 => integralPositive G N (n + 1) (Nat.succ_pos n)

/-- Positive-order notation agrees with the all-order construction. -/
theorem integral_eq_positive (n : ℕ) (hn : 0 < n) :
    integral G N n = integralPositive G N n hn := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ n => rfl

/-- The zeroth multiple integral is exactly the original scalar constant. -/
theorem integral_scalarKernel (c : ℝ) :
    integral G N 0 (scalarKernel (OrderedWienerFirst.Domain G N) c) = constant N c := by
  change constant N (scalar (OrderedWienerFirst.Domain G N)
    (embedScalar (OrderedWienerFirst.Domain G N) c)) = _
  rw [scalar_coe]

/-- Exact n! energy for every order, including the scalar zeroth tensor power. -/
theorem norm_integral_sq (n : ℕ)
    (h : OrderedWienerTensor.SymmetricPower (OrderedWienerFirst.Domain G N) n) :
    ‖integral G N n h‖ ^ 2 = (Nat.factorial n : ℝ) * ‖h‖ ^ 2 := by
  cases n with
  | zero =>
    change ‖constant N (scalar (OrderedWienerFirst.Domain G N) h.val)‖ ^ 2 = _
    rw [(constant N).norm_map, (scalar (OrderedWienerFirst.Domain G N)).norm_map]
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Submodule.norm_coe]
  | succ n => exact norm_integralPositive_sq G N (n + 1) (Nat.succ_pos n) h

/-- Exact all-order Wiener covariance on the full deterministic symmetric spaces. -/
theorem inner_integral (n : ℕ)
    (h k : OrderedWienerTensor.SymmetricPower (OrderedWienerFirst.Domain G N) n) :
    inner ℝ (integral G N n h) (integral G N n k) =
      (Nat.factorial n : ℝ) * inner ℝ h k :=
  OrderedWienerMultiple.inner_of_norm_sq (integral G N n) (Nat.factorial n : ℝ)
    (norm_integral_sq G N n) h k

/-- The all-order map extends every completed original ordered integral of positive order. -/
theorem integral_symmetricTensor (n : ℕ) (hn : 0 < n)
    (h : OrderedWienerCompletion.Domain G N n) :
    integral G N n (OrderedWienerIntegral.symmetricTensor G N n h) =
      OrderedWienerCompletion.integral G N n h := by
  rw [integral_eq_positive G N n hn]
  exact integralPositive_symmetricTensor G N n hn h

end Noise

end PAM.OrderedWienerFull
