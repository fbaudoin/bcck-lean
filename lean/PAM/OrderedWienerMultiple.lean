module

public import PAM.OrderedWienerIntegral

/-!
# Actual multiple integrals on the constructed symmetric rectangle range

The domain is a subspace of the genuine symmetric Hilbert tensor power. The
inverse deterministic realization and the actual ordered integral define a
continuous linear multiple integral with exact n! covariance. Equality of this
range with the full symmetric power remains a separate density obligation.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace PAM.OrderedWienerMultiple

/-- A scalar squared-norm identity for a real linear map gives its full
bilinear pairing identity by polarization. -/
theorem inner_of_norm_sq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (T : E →L[ℝ] F) (C : ℝ)
    (hn : ∀ h, ‖T h‖ ^ 2 = C * ‖h‖ ^ 2) (h k : E) :
    inner ℝ (T h) (T k) = C * inner ℝ h k := by
  have hi := hn (h + k)
  rw [map_add, norm_add_sq_real, hn, hn, norm_add_sq_real] at hi
  nlinarith only [hi]

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The constructed symmetric rectangle range, inside the standard symmetric
Hilbert tensor power with its inherited norm. -/
abbrev Range (n : ℕ) := LinearMap.range (OrderedWienerIntegral.symmetricTensor G N n).toLinearMap

/-- Exact n! energy makes the deterministic symmetric realization injective. -/
theorem injective_symmetricTensor (n : ℕ) :
    Function.Injective (OrderedWienerIntegral.symmetricTensor G N n) := by
  intro h k he
  have ht : OrderedWienerIntegral.tensor G N n h = OrderedWienerIntegral.tensor G N n k :=
    congrArg Subtype.val he
  have hn : ‖h - k‖ ^ 2 = 0 := by
    rw [← (OrderedWienerCompletion.integral G N n).norm_map,
      ← OrderedWienerIntegral.factorial_mul_norm_tensor_sq G N n]
    rw [map_sub, ht, sub_self]
    simp
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))

/-- The deterministic realization is a linear equivalence onto its actual range. -/
def equivalence (n : ℕ) : OrderedWienerCompletion.Domain G N n ≃ₗ[ℝ] Range G N n :=
  LinearEquiv.ofInjective (OrderedWienerIntegral.symmetricTensor G N n).toLinearMap
    (injective_symmetricTensor G N n)

/-- The linear multiple integral on actual symmetric deterministic tensors. -/
def linear (n : ℕ) : Range G N n →ₗ[ℝ] Lp ℝ 2 μ :=
  (OrderedWienerCompletion.integral G N n).toLinearMap.comp
    (equivalence G N n).symm.toLinearMap

/-- Every constructed symmetric rectangle tensor integrates to its actual
ordered Itô integral, including completed limits. -/
theorem linear_equivalence (n : ℕ) (h : OrderedWienerCompletion.Domain G N n) :
    linear G N n (equivalence G N n h) = OrderedWienerCompletion.integral G N n h := by
  simp only [linear, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, LinearIsometry.coe_toLinearMap]

set_option maxHeartbeats 800000 in
/-- Exact deterministic n! norm, before bundling continuity. -/
theorem norm_linear (n : ℕ) (h : Range G N n) :
    ‖linear G N n h‖ = Real.sqrt (Nat.factorial n : ℝ) * ‖h‖ := by
  obtain ⟨h, rfl⟩ := (equivalence G N n).surjective h
  rw [linear_equivalence]
  change ‖OrderedWienerCompletion.integral G N n h‖ =
    Real.sqrt (Nat.factorial n : ℝ) * ‖OrderedWienerIntegral.tensor G N n h‖
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact (OrderedWienerIntegral.factorial_mul_norm_tensor_sq G N n h).symm

/-- The actual continuous linear multiple integral on the constructed range.
No surjectivity onto the full symmetric Hilbert power is assumed. -/
def multipleIntegral (n : ℕ) : Range G N n →L[ℝ] Lp ℝ 2 μ :=
  (linear G N n).mkContinuous (Real.sqrt (Nat.factorial n : ℝ))
    (fun h ↦ (norm_linear G N n h).le)

/-- Agreement with every actual ordered integral in the deterministic completion. -/
theorem multipleIntegral_equivalence (n : ℕ) (h : OrderedWienerCompletion.Domain G N n) :
    multipleIntegral G N n (equivalence G N n h) =
      OrderedWienerCompletion.integral G N n h :=
  linear_equivalence G N n h

/-- Exact n! energy in the unchanged inherited symmetric tensor norm. -/
theorem norm_multipleIntegral_sq (n : ℕ) (h : Range G N n) :
    ‖multipleIntegral G N n h‖ ^ 2 = (Nat.factorial n : ℝ) * ‖h‖ ^ 2 := by
  change ‖linear G N n h‖ ^ 2 = _
  rw [norm_linear, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- The exact bilinear Wiener normalization on the actual symmetric tensor range. -/
theorem inner_multipleIntegral (n : ℕ) (h k : Range G N n) :
    inner ℝ (multipleIntegral G N n h) (multipleIntegral G N n k) =
      (Nat.factorial n : ℝ) * inner ℝ h k := by
  exact inner_of_norm_sq (multipleIntegral G N n) (Nat.factorial n : ℝ)
    (norm_multipleIntegral_sq G N n) h k

end PAM.OrderedWienerMultiple
