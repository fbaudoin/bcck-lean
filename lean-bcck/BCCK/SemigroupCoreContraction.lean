module
public import BCCK.PositiveFormContraction
public import BCCK.SemigroupAveragedEnergy

/-! # Actual semigroup contraction of its positive generator energy

The true resolvent derives domain invariance and generator commutation. Actual
ambient contractions bound every power energy, and positive-form log-convexity
therefore proves energy contraction without a spectral or form premise.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal InnerProductSpace
noncomputable section
namespace BCCK.SemigroupCoreContraction
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (T : ℝ≥0 → H →L[ℝ] H)
  (hc : ∀ f, Continuous (fun t : ℝ≥0 ↦ T t f))
  (hcon : ∀ t f, ‖T t f‖ ≤ ‖f‖)
  (hsym : ∀ t f g, inner ℝ (T t f) g = inner ℝ f (T t g))
  (hadd : ∀ t s, (T t).comp (T s) = T (t+s))
  (hzero : T 0 = ContinuousLinearMap.id ℝ H)
local notation "P" => SourceSemigroupKernelSymmetry.extend T
local notation "R" => SymmetricSemigroupResolvent.operator T hc hcon
local notation "inj" => SymmetricSemigroupResolvent.injective_operator T hc hcon hsym hadd hzero
local notation "D" => SymmetricResolventOperator.domain R
local notation "A" => SymmetricResolventOperator.operator R inj
local notation "E" => ResolventForm.energy R inj

include hc hcon hadd in
theorem resolvent_comm (t : ℝ≥0) (f : H) : T t (R f) = R (T t f) := by
  simpa only [SourceSemigroupKernelSymmetry.extend, Real.toNNReal_coe] using
    SemigroupResolventEvolution.evolution_resolvent_comm T hc hcon hadd t t.coe_nonneg f

def coreAction (t : ℝ≥0) : D →ₗ[ℝ] D where
  toFun u := ⟨T t u, by
    obtain ⟨f,hf⟩ := u.property
    refine ⟨T t f, ?_⟩
    rw [← hf]
    exact (resolvent_comm T hc hcon hadd t f).symm⟩
  map_add' u v := Subtype.ext ((T t).map_add u v)
  map_smul' a u := Subtype.ext ((T t).map_smul a u)

local notation "B" => coreAction T hc hcon hadd

theorem preimage_coreAction (t : ℝ≥0) (u : D) :
    SymmetricResolventOperator.preimage R inj (B t u) =
      T t (SymmetricResolventOperator.preimage R inj u) := by
  apply inj
  rw [SymmetricResolventOperator.resolvent_preimage]
  have he := resolvent_comm T hc hcon hadd t (SymmetricResolventOperator.preimage R inj u)
  rw [SymmetricResolventOperator.resolvent_preimage] at he
  exact he

theorem operator_coreAction (t : ℝ≥0) (u : D) : A (B t u) = T t (A u) := by
  rw [SymmetricResolventOperator.operator_apply, preimage_coreAction T hc hcon hsym hadd hzero,
    SymmetricResolventOperator.operator_apply, map_sub]
  rfl

theorem hasRightDerivative_core (u : D) : SemigroupGeneratorGraph.HasRightDerivative T u (A u) := by
  have hd := SemigroupResolventEvolution.hasDerivWithinAt_zero T hc hcon hadd hzero
    (SymmetricResolventOperator.preimage R inj u)
  rw [SymmetricResolventOperator.resolvent_preimage] at hd
  exact hd

theorem energy_nonneg (u : D) : 0 ≤ E u u :=
  ResolventForm.energy_nonneg R inj
    (fun v ↦ SemigroupGeneratorGraph.inner_nonpos_of_rightDerivative T hcon hzero
      (hasRightDerivative_core T hc hcon hsym hadd hzero v)) u

theorem energy_action_symmetric (t : ℝ≥0) (u v : D) : E (B t u) v = E u (B t v) := by
  change -inner ℝ (A (B t u)) (v : H) = -inner ℝ (A u) (T t v)
  rw [operator_coreAction T hc hcon hsym hadd hzero, hsym]

theorem energy_action_le (t : ℝ≥0) (u : D) : E (B t u) (B t u) ≤ E u u := by
  have hpow : ∀ n : ℕ, ‖(((B t)^n) u : H)‖ ≤ ‖(u : H)‖ ∧
      ‖A (((B t)^n) u)‖ ≤ ‖A u‖ := by
    intro n
    induction n with
    | zero => simp only [pow_zero, one_apply_eq_self, le_refl, and_self]
    | succ n ih =>
      rw [pow_succ']
      change ‖T t (((B t)^n) u : H)‖ ≤ _ ∧ ‖A (B t (((B t)^n) u))‖ ≤ _
      rw [operator_coreAction T hc hcon hsym hadd hzero]
      exact ⟨(hcon t _).trans ih.1,(hcon t _).trans ih.2⟩
  apply PositiveFormContraction.apply_le_of_bounded_powers (ResolventForm.bilinear R inj)
    (ResolventForm.energy_symm R inj (SymmetricSemigroupResolvent.inner_operator T hc hcon hsym))
    (energy_nonneg T hc hcon hsym hadd hzero) (B t)
    (energy_action_symmetric T hc hcon hsym hadd hzero t) u (‖A u‖ * ‖(u : H)‖)
  intro n
  change -inner ℝ (A (((B t)^n) u)) ((((B t)^n) u) : H) ≤ _
  calc
    _ ≤ |inner ℝ (A (((B t)^n) u)) ((((B t)^n) u) : H)| := neg_le_abs _
    _ ≤ ‖A (((B t)^n) u)‖ * ‖((((B t)^n) u) : H)‖ := by
      simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ)
        (A (((B t)^n) u)) ((((B t)^n) u) : H)
    _ ≤ _ := mul_le_mul (hpow n).2 (hpow n).1 (norm_nonneg _) (norm_nonneg _)
end BCCK.SemigroupCoreContraction
