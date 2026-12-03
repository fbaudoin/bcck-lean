module

public import BCCK.SourceBallKilledResolvent
public import BCCK.SymmetricResolventOperator
public import BCCK.SemigroupGeneratorGraph

/-! # Full actual unbounded generator of the original supported killed semigroup

The actual source resolvent constructs its partial inverse-range operator.
The proved vector FTC and converse derivative characterization identify its
ENTIRE graph with literal right differentiation of the SAME original supported
killed orbit. Its domain is dense, its graph closed, its genuine Mathlib partial
adjoint equals it, and contraction gives the nonpositive source sign. No bounded
original generator, supplied generator/domain equality, or canonical Dirichlet
part-form energy identification is assumed.
-/

@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal NNReal Classical InnerProductSpace
noncomputable section
namespace BCCK.SourceBallKilledGenerator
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





local notation "S" => SourceBallKilledState.space μ z R
local notation "T" => SourceBallKilledState.evolution μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "ct" => SourceBallKilledState.continuous_orbit μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "con" => SourceBallKilledState.norm_apply_le μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "add" => SourceBallKilledState.evolution_comp μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "zero" => SourceBallKilledState.evolution_zero μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "R₁" => SourceBallKilledResolvent.operator μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "inj" => SourceBallKilledResolvent.injective_operator μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "rsym" => SourceBallKilledResolvent.inner_operator μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R

/-- The actual partial generator on the supported state, constructed from its actual resolvent. -/
def operator : S →ₗ.[ℝ] S := SymmetricResolventOperator.operator R₁ inj

local notation "A" => operator μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
  hlaw hlower hupper hp hsym z R

theorem domain_eq_range : (A).domain = (R₁).range := rfl

/-- The entire actual generator domain is its literal existential right-derivative domain. -/
theorem domain_eq_rightDomain : (A).domain = SemigroupGeneratorGraph.rightDomain T := by
  change (R₁).range = _
  exact (SemigroupGeneratorGraph.rightDomain_eq_range T ct con add zero).symm

/-- The actual graph is the literal original supported killed orbit's full right-derivative relation. -/
theorem mem_graph_iff (q : S × S) : q ∈ (A).graph ↔
    HasDerivWithinAt (fun t : ℝ ↦ T t.toNNReal q.1) q.2 (Ici 0) 0 := by
  change q ∈ (SymmetricResolventOperator.operator R₁ inj).graph ↔ _
  rw [SymmetricResolventOperator.mem_graph_iff]
  exact (SemigroupGeneratorGraph.rightDerivative_iff_resolvent T ct con add zero q.1 q.2).symm

theorem resolvent_equation (q : S × S) : q ∈ (A).graph ↔ R₁ (q.1-q.2) = q.1 :=
  SymmetricResolventOperator.mem_graph_iff R₁ inj q

theorem dense_domain : Dense ((A).domain : Set S) :=
  SymmetricResolventOperator.dense_domain R₁ inj rsym

theorem isClosed_operator : (A).IsClosed := SymmetricResolventOperator.isClosed_operator R₁ inj

/-- Actual Mathlib unbounded selfadjointness, including full adjoint-domain equality. -/
theorem isSelfAdjoint_operator : IsSelfAdjoint A :=
  SymmetricResolventOperator.isSelfAdjoint_operator R₁ inj rsym

theorem inner_operator (u v : (A).domain) :
    inner ℝ (A u) (v : S) = inner ℝ (u : S) (A v) :=
  SymmetricResolventOperator.inner_operator R₁ inj rsym u v

theorem hasRightDerivative_operator (u : (A).domain) :
    HasDerivWithinAt (fun t : ℝ ↦ T t.toNNReal (u : S)) (A u) (Ici 0) 0 :=
  (mem_graph_iff μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp hsym z R ((u : S), A u)).mp (LinearPMap.mem_graph A u)

/-- The genuine original supported killed generator has the source nonpositive sign. -/
theorem inner_operator_nonpos (u : (A).domain) : inner ℝ (u : S) (A u) ≤ 0 :=
  SemigroupGeneratorGraph.inner_nonpos_of_rightDerivative T con zero
    (hasRightDerivative_operator μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp hsym z R u)

end BCCK.SourceBallKilledGenerator
