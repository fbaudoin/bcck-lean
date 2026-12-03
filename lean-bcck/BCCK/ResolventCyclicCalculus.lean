module

public import BCCK.GeneratorScalarMeasure
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Analysis.Normed.Operator.Extend

/-! # Derived cyclic spectral L² action for the actual original resolvent

Exact norm moments descend the actual continuous calculus through scalar
L² equivalence, then extend it isometrically by proved continuous-function density.
This constructs a vector-specific cyclic map; no common unitary model is assumed.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.ResolventCyclicCalculus
open HeatResolventRangeCalculus

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hc : HeatLaplaceResolvent.OrbitContinuous μ p hp hn hmass hsym r C hu)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
local notation "H" => Lp ℂ 2 μ
local notation "R" => HeatResolventComplexification.operator μ p hp hn hmass hsym r C hu hc
local notation "L" => calculus μ p hp hn hmass hsym r C hu hc hCK

local notation "ν" => ResolventSpectralMeasure.measure μ p hp hn hmass hsym r C hu hc hCK

/-- Actual continuous functional calculus applied to one original vector, as a real-linear map. -/
def continuousAction (u : H) : C(Coordinate, ℝ) →ₗ[ℝ] H where
  toFun f := L f u
  map_add' f g := by simp only [map_add, add_apply]
  map_smul' a f := by simp only [map_smul, smul_apply, RingHom.id_apply]

/-- The actual continuous cyclic action has exactly the scalar L² norm. -/
theorem norm_continuousAction (u : H) (f : C(Coordinate, ℝ)) :
    ‖continuousAction μ p hp hn hmass hsym r C hu hc hCK u f‖ =
      ‖ContinuousMap.toLp 2 (ν u) ℝ f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [continuousAction, LinearMap.coe_mk, AddHom.coe_mk,
    ResolventSpectralMeasure.norm_calculus_apply_sq μ p hp hn hmass hsym r C hu hc hCK]
  rw [← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (ν u) f] with ρ hρ
  rw [hρ, pow_two]

/-- The actual coordinate scalar L² space is the completion of genuine continuous functions. -/
theorem dense_continuous (u : H) :
    DenseRange (ContinuousMap.toLp (E := ℝ) 2 (ν u) ℝ).toLinearMap := by
  exact ContinuousMap.toLp_denseRange (p := 2) ℝ (ν u) ℝ (by norm_num)

/-- A genuinely constructed vector-specific cyclic spectral isometry into the original L² space. -/
def action (u : H) : Lp ℝ 2 (ν u) →ₗᵢ[ℝ] H :=
  (continuousAction μ p hp hn hmass hsym r C hu hc hCK u).extendOfIsometry
    (dense_continuous μ p hp hn hmass hsym r C hu hc hCK u)
    (norm_continuousAction μ p hp hn hmass hsym r C hu hc hCK u)

/-- The derived cyclic action agrees exactly with the actual original continuous calculus. -/
theorem action_toLp (u : H) (f : C(Coordinate, ℝ)) :
    action μ p hp hn hmass hsym r C hu hc hCK u (ContinuousMap.toLp 2 (ν u) ℝ f) = L f u := by
  change (continuousAction μ p hp hn hmass hsym r C hu hc hCK u).extendOfNorm _ _ = _
  exact LinearMap.extendOfNorm_eq
    (dense_continuous μ p hp hn hmass hsym r C hu hc hCK u)
    ⟨1, fun f ↦ by
      rw [one_mul]
      exact (norm_continuousAction μ p hp hn hmass hsym r C hu hc hCK u f).le⟩ f

/-- Every genuine scalar L² limit yields an actual original-vector calculus limit. -/
theorem tendsto_action {ι : Type*} {l : Filter ι} (u : H) (f : ι → C(Coordinate, ℝ))
    (v : Lp ℝ 2 (ν u))
    (hv : Filter.Tendsto (fun i ↦ ContinuousMap.toLp 2 (ν u) ℝ (f i)) l (𝓝 v)) :
    Filter.Tendsto (fun i ↦ L (f i) u) l
      (𝓝 (action μ p hp hn hmass hsym r C hu hc hCK u v)) := by
  have he := (action μ p hp hn hmass hsym r C hu hc hCK u).continuous.continuousAt.tendsto.comp hv
  convert he using 1
  funext i
  exact (action_toLp μ p hp hn hmass hsym r C hu hc hCK u (f i)).symm

end BCCK.ResolventCyclicCalculus
