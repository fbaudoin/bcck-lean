module

public import BCCK.HeatResolventComplexification
public import BCCK.HeatResolventEvolution
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Actual original complex L² heat evolution and its resolvent-range derivative

Both components use the literal original real heat evolution and original
measure. Complex linearity and contraction are proved through the existing
actual component bridge. Original orbit C0 remains an explicit adapter.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace BCCK.HeatComplexEvolution
open HeatResolventComplexification

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
local notation "P" => HeatL2Decay.evolution μ p hp hn hmass hsym r C hu
local notation "H" => Lp ℂ 2 μ

/-- Literal bounded real-linear extension of the actual original heat operator at a fixed time. -/
def realEvolution (t : ℝ) : H →L[ℝ] H :=
  (ofReal μ).comp ((P t).comp (realPart μ)) +
    Complex.I • (ofReal μ).comp ((P t).comp (imagPart μ))

/-- Exact original-measure component construction. -/
theorem realEvolution_apply (t : ℝ) (f : H) :
    realEvolution μ p hp hn hmass hsym r C hu t f =
      ofReal μ (P t (realPart μ f)) + Complex.I • ofReal μ (P t (imagPart μ f)) := rfl

/-- The actual component construction preserves every genuine complex scalar. -/
theorem realEvolution_smul (t : ℝ) (a : ℂ) (f : H) :
    realEvolution μ p hp hn hmass hsym r C hu t (a • f) =
      a • realEvolution μ p hp hn hmass hsym r C hu t f := by
  rw [realEvolution_apply, HeatResolventComplexification.realPart_smul, imagPart_smul,
    map_sub, map_add,
    map_smul, map_smul, map_smul, map_smul, pair_smul, realEvolution_apply]

/-- Actual complex-linear original heat evolution on the original complex L² space. -/
def evolution (t : ℝ) : H →L[ℂ] H where
  toFun := realEvolution μ p hp hn hmass hsym r C hu t
  map_add' := map_add (realEvolution μ p hp hn hmass hsym r C hu t)
  map_smul' := realEvolution_smul μ p hp hn hmass hsym r C hu t
  cont := (realEvolution μ p hp hn hmass hsym r C hu t).continuous

/-- Exact actual complex heat formula, with the original real heat action on each component. -/
theorem evolution_apply (t : ℝ) (f : H) :
    evolution μ p hp hn hmass hsym r C hu t f =
      ofReal μ (P t (realPart μ f)) + Complex.I • ofReal μ (P t (imagPart μ f)) := rfl

/-- Every original complex L² vector contracts under every actual extended heat time. -/
theorem norm_evolution_le (t : ℝ) (f : H) :
    ‖evolution μ p hp hn hmass hsym r C hu t f‖ ≤ ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    _ = ‖P t (realPart μ f)‖ ^ 2 + ‖P t (imagPart μ f)‖ ^ 2 := by
      rw [evolution_apply, norm_sq_pair]
    _ ≤ ‖realPart μ f‖ ^ 2 + ‖imagPart μ f‖ ^ 2 := by
      apply add_le_add
      · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
          (HeatL2Decay.norm_evolution_le μ p hp hn hmass hsym r C hu t _)
      · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
          (HeatL2Decay.norm_evolution_le μ p hp hn hmass hsym r C hu t _)
    _ = _ := (norm_sq_split μ f).symm

/-- The actual complex heat operator norm is at most one. -/
theorem norm_evolution_operator_le (t : ℝ) :
    ‖evolution μ p hp hn hmass hsym r C hu t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simpa only [one_mul] using norm_evolution_le μ p hp hn hmass hsym r C hu t f

/-- The actual complex time-zero heat operator is identity. -/
@[simp] theorem evolution_zero :
    evolution μ p hp hn hmass hsym r C hu 0 = ContinuousLinearMap.id ℂ H := by
  apply ContinuousLinearMap.ext
  intro f
  rw [evolution_apply, HeatL2Decay.evolution_zero]
  simpa only [ContinuousLinearMap.id_apply] using (decomposition μ f).symm

/-- Actual real heat is recovered on its original real-to-complex L² inclusion. -/
theorem evolution_ofReal (t : ℝ) (f : Lp ℝ 2 μ) :
    evolution μ p hp hn hmass hsym r C hu t (ofReal μ f) = ofReal μ (P t f) := by
  rw [evolution_apply, HeatResolventComplexification.realPart_ofReal, imagPart_ofReal,
    map_zero, map_zero,
    smul_zero, add_zero]

variable (hc : HeatLaplaceResolvent.OrbitContinuous μ p hp hn hmass hsym r C hu)
local notation "R" => HeatResolventComplexification.operator μ p hp hn hmass hsym r C hu hc
local notation "Rr" => HeatLaplaceResolvent.operator μ p hp hn hmass hsym r C hu hc

include hc in
/-- Original actual real orbit C0 gives genuine actual complex orbit continuity. -/
theorem continuous_orbit (f : H) :
    Continuous (fun t : ℝ ↦ evolution μ p hp hn hmass hsym r C hu t f) := by
  have hr := (ofReal μ).continuous.comp
    (HeatLaplaceResolvent.continuous_orbit μ p hp hn hmass hsym r C hu hc (realPart μ f))
  have hi := (ofReal μ).continuous.comp
    (HeatLaplaceResolvent.continuous_orbit μ p hp hn hmass hsym r C hu hc (imagPart μ f))
  exact hr.add (hi.const_smul Complex.I)

variable (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
  Integrable (fun z ↦ p s x z * p t z y) μ ∧
    (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
include hCK

/-- Both actual real range derivatives give the actual complex range derivative at positive time. -/
theorem hasDerivAt_evolution_resolvent (t : ℝ) (ht : 0 < t) (f : H) :
    HasDerivAt (fun s : ℝ ↦ evolution μ p hp hn hmass hsym r C hu s (R f))
      (evolution μ p hp hn hmass hsym r C hu t (R f) -
        evolution μ p hp hn hmass hsym r C hu t f) t := by
  have hr := (ofReal μ).hasFDerivAt.comp_hasDerivAt t
    (HeatResolventEvolution.hasDerivAt_evolution_resolvent μ p hp hn hmass hsym r C hu hCK hc
      t ht (realPart μ f))
  have hi := (ofReal μ).hasFDerivAt.comp_hasDerivAt t
    (HeatResolventEvolution.hasDerivAt_evolution_resolvent μ p hp hn hmass hsym r C hu hCK hc
      t ht (imagPart μ f))
  have hd := hr.add (hi.const_smul Complex.I)
  have he : (fun s : ℝ ↦ evolution μ p hp hn hmass hsym r C hu s (R f)) =
      (fun s : ℝ ↦ ofReal μ (P s (Rr (realPart μ f))) +
        Complex.I • ofReal μ (P s (Rr (imagPart μ f)))) := by
    funext s
    rw [evolution_apply, realPart_operator, imagPart_operator]
  rw [he]
  convert hd using 1
  · rfl
  · rw [evolution_apply, evolution_apply, realPart_operator, imagPart_operator]
    simp only [map_sub, smul_sub]
    abel

/-- Actual complex heat and actual complex resolvent commute at every nonnegative time. -/
theorem evolution_resolvent_comm (t : ℝ) (ht : 0 ≤ t) (f : H) :
    evolution μ p hp hn hmass hsym r C hu t (R f) =
      R (evolution μ p hp hn hmass hsym r C hu t f) := by
  rw [evolution_apply, realPart_operator, imagPart_operator, operator_apply]
  have hr : realPart μ (evolution μ p hp hn hmass hsym r C hu t f) = P t (realPart μ f) := by
    rw [evolution_apply, realPart_pair]
  have hi : imagPart μ (evolution μ p hp hn hmass hsym r C hu t f) = P t (imagPart μ f) := by
    rw [evolution_apply, imagPart_pair]
  rw [hr, hi, HeatResolventEvolution.evolution_resolvent_comm
    μ p hp hn hmass hsym r C hu hCK hc t ht (realPart μ f),
    HeatResolventEvolution.evolution_resolvent_comm
      μ p hp hn hmass hsym r C hu hCK hc t ht (imagPart μ f)]

/-- The actual complex resolvent has dense original complex L² range. -/
theorem denseRange_resolvent : DenseRange R := by
  have ho : (R).rangeᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro f hf
    have he := hf (R (R f)) ⟨R f, rfl⟩
    rw [HeatResolventComplexification.inner_operator μ p hp hn hmass hsym r C hu hc] at he
    have hz : R f = 0 := inner_self_eq_zero.mp he
    apply HeatResolventComplexification.injective_operator μ p hp hn hmass hsym r C hu hc hCK
    simpa only [map_zero] using hz
  change Dense ((R).range : Set H)
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (Submodule.topologicalClosure_eq_top_iff.mpr ho)

end BCCK.HeatComplexEvolution

