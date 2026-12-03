module
public import BCCK.GaussianDivergence
public import BCCK.WienerGradientEnergy

/-! # Actual finite-chaos divergence as original symmetric tensor creation

A deterministic original temporal vector times an actual original chaos
observable belongs to the genuine divergence domain. Its output is the next
original Wiener integral of the genuine symmetrized prepended tensor.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped TensorProduct DirectSum
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.WienerDivergenceCreation
open PAM.OrderedWienerTensor FiniteWienerPolynomials
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "T" => TemporalNoise.Space H

/-- The original completed tensor with actual retained vector and actual completed tail. -/
def prepend (n : ℕ) (h : T) (g : HilbertPower T n) : HilbertPower T (n + 1) :=
  (WienerTailSymmetry.split T n).symm
    ((h ⊗ₜ[ℝ] g : T ⊗[ℝ] HilbertPower T n) : Completion (T ⊗[ℝ] HilbertPower T n))

omit [CompleteSpace H] in
/-- Splitting the actual prepended tensor returns exactly its original first vector and tail. -/
theorem split_prepend (n : ℕ) (h : T) (g : HilbertPower T n) :
    WienerTailSymmetry.split T n (prepend (H := H) n h g) =
      ((h ⊗ₜ[ℝ] g : T ⊗[ℝ] HilbertPower T n) : Completion (T ⊗[ℝ] HilbertPower T n)) :=
  (WienerTailSymmetry.split T n).apply_symm_apply _

omit [CompleteSpace H] in
/-- A genuinely symmetric original tail is fixed by the actual right-tail average. -/
theorem rightAverage_prepend (n : ℕ) (h : T) (g : SymmetricPower T n) :
    WienerTailSymmetry.rightAverage T n (prepend (H := H) n h g) =
      WienerTailSymmetry.split T n (prepend (H := H) n h g) := by
  change (TensorProduct.mapL (ContinuousLinearMap.id ℝ T) (average T n)).completion
    (WienerTailSymmetry.split T n (prepend (H := H) n h g)) = _
  rw [split_prepend, ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_tmul,
    ContinuousLinearMap.id_apply, average_eq_self]

/-- Actual retained-slot integration gives the literal random original Hilbert-vector row. -/
theorem firstSlot_prepend (n : ℕ) (h : T) (g : SymmetricPower T n) :
    WienerChaosGradient.firstSlot D basis n (prepend (H := H) n h g) =
      PAM.ScalarTensorLp.row P h (HilbertWienerTransport.integral D basis n g) := by
  change PAM.ScalarTensorLp.realize P
    ((TensorProduct.mapL (ContinuousLinearMap.id ℝ T)
      (MultipleWienerIntegral.integral D basis n)).completion
        (WienerTailSymmetry.split T n (prepend (H := H) n h g))) = _
  rw [split_prepend, ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_tmul,
    ContinuousLinearMap.id_apply, PAM.ScalarTensorLp.realize_tmul,
    MultipleWienerIntegral.integral_symmetric]

/-- Original degree multiplicity and factorial covariance give the true creation pairing. -/
theorem inner_component_row (n : ℕ) (f : SymmetricPower T (n + 1)) (h : T)
    (g : SymmetricPower T n) :
    inner ℝ (WienerChaosGradient.component D basis n f)
      (PAM.ScalarTensorLp.row P h (HilbertWienerTransport.integral D basis n g)) =
        ((n + 1).factorial : ℝ) * inner ℝ f.val (prepend (H := H) n h g) := by
  rw [← firstSlot_prepend]
  change inner ℝ ((n + 1 : ℝ) • WienerChaosGradient.firstSlot D basis n f)
    (WienerChaosGradient.firstSlot D basis n (prepend (H := H) n h g)) = _
  rw [real_inner_smul_left, WienerGradientEnergy.inner_firstSlot,
    WienerTailSymmetry.rightAverage_symmetric, rightAverage_prepend,
    (WienerTailSymmetry.split T n).inner_map_map, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

omit [CompleteSpace H] in
/-- Averaging the created tensor preserves pairing against every genuine symmetric source kernel. -/
theorem inner_average_fixed (k : ℕ) (f : HilbertPower T k) (g : SymmetricPower T k) :
    inner ℝ (average T k f) g.val = inner ℝ f g.val := by
  classical
  have hi (q : Equiv.Perm (Fin k)) : inner ℝ (permute T q f) g.val = inner ℝ f g.val := by
    calc
      _ = inner ℝ (permute T q f) (permute T q g.val) := by rw [g.property q]
      _ = _ := (permute T q).inner_map_map f g.val
  simp only [PAM.OrderedWienerTensor.average, smul_apply, sum_apply,
    LinearIsometry.coe_toContinuousLinearMap, real_inner_smul_left, sum_inner, hi,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hn : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

/-- The actual next original scalar chaos class of the symmetrized created tensor. -/
def creation (n : ℕ) (h : T) (g : SymmetricPower T n) : NoiseL2 D :=
  gradeIntegral D basis (n + 1)
    (HilbertSymmetrization.projection T (n + 1) (prepend (H := H) n h g))

/-- Literal creation satisfies ALL actual finite original Gaussian gradient tests. -/
theorem finite_duality (n : ℕ) (h : T) (g : SymmetricPower T n) (a : Coefficients H) :
    inner ℝ (creation D basis n h g) (integral D basis a) =
      inner ℝ (PAM.ScalarTensorLp.row P h (HilbertWienerTransport.integral D basis n g))
        (gradient D basis a) := by
  classical
  induction a using DirectSum.induction_on with
  | zero => simp only [map_zero, inner_zero_right]
  | of k f =>
    change inner ℝ (creation D basis n h g) (integral D basis
      (DirectSum.lof ℝ ℕ (fun j ↦ ↥(HilbertWienerTransport.Kernel H j)) k f)) =
      inner ℝ (PAM.ScalarTensorLp.row P h (HilbertWienerTransport.integral D basis n g))
        (gradient D basis (DirectSum.lof ℝ ℕ
          (fun j ↦ ↥(HilbertWienerTransport.Kernel H j)) k f))
    rw [integral_lof, gradient, DirectSum.toModule_lof]
    by_cases hk : k = n + 1
    · subst k
      change inner ℝ (HilbertWienerTransport.integral D basis (n + 1)
        (HilbertSymmetrization.projection T (n + 1) (prepend (H := H) n h g)))
        (HilbertWienerTransport.integral D basis (n + 1) f) = _
      rw [HilbertWienerTransport.inner_integral]
      change ((n + 1).factorial : ℝ) * inner ℝ
        (average T (n + 1) (prepend (H := H) n h g)) f.val = _
      rw [inner_average_fixed]
      change ((n + 1).factorial : ℝ) * inner ℝ (prepend (H := H) n h g) f.val =
        inner ℝ (PAM.ScalarTensorLp.row P h (HilbertWienerTransport.integral D basis n g))
          (WienerChaosGradient.component D basis n f)
      calc
        _ = ((n + 1).factorial : ℝ) * inner ℝ f.val (prepend (H := H) n h g) :=
          congrArg (fun z : ℝ ↦ ((n + 1).factorial : ℝ) * z) (real_inner_comm _ _)
        _ = inner ℝ (WienerChaosGradient.component D basis n f)
            (PAM.ScalarTensorLp.row P h (HilbertWienerTransport.integral D basis n g)) :=
          (inner_component_row D basis n f h g).symm
        _ = _ := real_inner_comm _ _
    · change inner ℝ (HilbertWienerTransport.integral D basis (n + 1)
        (HilbertSymmetrization.projection T (n + 1) (prepend (H := H) n h g)))
        (HilbertWienerTransport.integral D basis k f) = _
      rw [HilbertWienerTransport.inner_integral_of_ne D basis (n + 1) k (Ne.symm hk)]
      cases k with
      | zero =>
        change 0 = inner ℝ _ (0 : Lp T 2 P)
        rw [inner_zero_right]
      | succ k =>
        rw [← firstSlot_prepend]
        change 0 = inner ℝ (WienerChaosGradient.firstSlot D basis n (prepend (H := H) n h g))
          ((k + 1 : ℝ) • WienerChaosGradient.firstSlot D basis k f)
        rw [real_inner_smul_right, WienerChaosGradient.inner_firstSlot_of_ne D basis n k
          (fun he ↦ hk (congrArg Nat.succ he.symm)), mul_zero]
  | add a b ha hb =>
    simpa only [map_add, inner_add_right] using congrArg₂ (· + ·) ha hb

/-- Actual random finite-chaos rows belong to the true divergence domain with genuine next-order value. -/
theorem divergence_row (n : ℕ) (h : T) (g : SymmetricPower T n) :
    ∃ hu : PAM.ScalarTensorLp.row P h (HilbertWienerTransport.integral D basis n g) ∈
        (GaussianDivergence.divergence D basis).domain,
      GaussianDivergence.divergence D basis
        ⟨PAM.ScalarTensorLp.row P h (HilbertWienerTransport.integral D basis n g), hu⟩ =
          creation D basis n h g :=
  GaussianDivergence.divergence_of_finite D basis _ _ (finite_duality D basis n h g)

end BCCK.WienerDivergenceCreation
