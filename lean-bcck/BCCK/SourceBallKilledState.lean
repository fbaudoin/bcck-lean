module

public import BCCK.SupportedHilbertState
public import BCCK.SourceBallKilledSymmetry

/-! # SAME original killed evolution on its actual supported Hilbert state

The true ball projection has a closed Hilbert range. Actual original CK at
zero supplies state invariance; restricting the SAME killed operators gives
identity at zero, literal CK, contractions, C0 and selfadjointness on that
range. Its ambient representative is the original killed-kernel integral.
No zero-time density or canonical Dirichlet energy-domain identity is assumed.
-/

@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal NNReal Classical
noncomputable section
namespace BCCK.SourceBallKilledState
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (hc : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun s : ℝ≥0 ↦ B s ω))
  (r dw c C : ℝ) (hdw : 1 < dw) (hcv : 0 < c) (hCv : 0 < C)
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (hlower : ∀ s > 0, ∀ x y,
    c * s ^ (-r) * Real.exp (-(C * (dist x y ^ dw / s) ^ (1 / (dw - 1)))) ≤ p s x y)
  (hupper : ∀ s > 0, ∀ x y,
    p s x y ≤ C * s ^ (-r) * Real.exp (-(c * (dist x y ^ dw / s) ^ (1 / (dw - 1)))))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x) (z : X) (R : ℝ)



local notation "Q" => L2SetProjection.operator μ (Metric.ball z R) measurableSet_ball
local notation "E" =>
  SourceBallKilledEvolution.evolution μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp hsym z R
local notation "κ" =>
  SourceBallKilledSemigroup.kernel μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp z R

omit [SecondCountableTopology X] [SFinite μ] in
theorem projection_idempotent : IsIdempotentElem Q :=
  L2SetProjection.idempotent μ (Metric.ball z R) measurableSet_ball

/-- Actual closed Hilbert state, with no energy-domain equality. -/
def space : ClosedSubmodule ℝ (Lp ℝ 2 μ) :=
  SupportedHilbertState.state Q (projection_idempotent μ z R)

/-- CK at time zero gives actual all-time state invariance. -/
theorem left_absorption (t : ℝ≥0) : (Q).comp (E t) = E t := by
  have he := SourceBallKilledEvolution.evolution_comp μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp hsym z R 0 t
  simpa only [SourceBallKilledEvolution.evolution_zero, zero_add] using he

/-- SAME original killed evolution on its true supported Hilbert state. -/
def evolution (t : ℝ≥0) : space μ z R →L[ℝ] space μ z R :=
  SupportedHilbertState.operator Q (projection_idempotent μ z R) E
    (left_absorption μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp hsym z R) t

local notation "T" => evolution μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
  hlaw hlower hupper hp hsym z R

theorem evolution_coe (t : ℝ≥0) (u : space μ z R) : (T t u : Lp ℝ 2 μ) = E t u := rfl

theorem evolution_zero : T 0 = ContinuousLinearMap.id ℝ (space μ z R) :=
  SupportedHilbertState.operator_zero Q (projection_idempotent μ z R) E
    (left_absorption μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp hsym z R)
    (SourceBallKilledEvolution.evolution_zero μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp hsym z R)

theorem evolution_comp (t s : ℝ≥0) : (T t).comp (T s) = T (t+s) :=
  SupportedHilbertState.operator_comp Q (projection_idempotent μ z R) E
    (left_absorption μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp hsym z R)
    (SourceBallKilledEvolution.evolution_comp μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp hsym z R) t s

theorem norm_apply_le (t : ℝ≥0) (u : space μ z R) : ‖T t u‖ ≤ ‖u‖ :=
  SourceBallKilledC0.norm_apply_le μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp hsym z R t u

theorem norm_evolution_le (t : ℝ≥0) : ‖T t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  simpa only [one_mul] using norm_apply_le μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp hsym z R t u

theorem continuous_orbit (u : space μ z R) : Continuous (fun t : ℝ≥0 ↦ T t u) :=
  SupportedHilbertState.continuous_operator Q (projection_idempotent μ z R) E
    (left_absorption μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp hsym z R)
    (SourceBallKilledC0.continuous_orbit μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp hsym z R) u

theorem inner_evolution (t : ℝ≥0) (u v : space μ z R) :
    inner ℝ (T t u) v = inner ℝ u (T t v) :=
  SourceBallKilledSymmetry.inner_evolution μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp hsym z R t u v

theorem isSelfAdjoint_evolution (t : ℝ≥0) : IsSelfAdjoint (T t) :=
  SupportedHilbertState.selfAdjoint_operator Q (projection_idempotent μ z R) E
    (left_absorption μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp hsym z R)
    (SourceBallKilledSymmetry.inner_evolution μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp hsym z R) t

theorem evolution_ae (t : ℝ≥0) (u : space μ z R) :
    ((T t u : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] fun x ↦ ∫ y, (u : Lp ℝ 2 μ) y ∂κ t x :=
  SourceBallKilledEvolution.evolution_ae μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp hsym z R t u

end BCCK.SourceBallKilledState
