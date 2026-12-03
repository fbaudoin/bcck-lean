module

public import BCCK.HeatGeneratorMaximality

/-! # Actual adjoint-domain equality for the original unbounded heat generator

The adjoint relation is the literal Hilbert pairing against every vector in
the full actual right-generator domain. Testing actual resolvent images proves
that this relation has exactly the original generator's domain and values.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace BCCK.HeatGeneratorAdjoint

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (hc : HeatLaplaceResolvent.OrbitContinuous μ p hp hn hmass hsym r C hu)

local notation "R" => HeatLaplaceResolvent.operator μ p hp hn hmass hsym r C hu hc
local notation "A" => HeatGeneratorMaximality.operator μ p hp hn hmass hsym r C hu hCK hc
local notation "D" => HeatGeneratorMaximality.rightDomain μ p hp hn hmass hsym r C hu

/-- The literal adjoint relation tested on the full actual original heat-generator domain. -/
def AdjointRelation (f g : Lp ℝ 2 μ) : Prop :=
  ∀ u : D, inner ℝ (A u) f = inner ℝ (u : Lp ℝ 2 μ) g

/-- Testing every actual resolvent image determines the exact bounded-resolvent equation. -/
theorem resolvent_eq_of_adjointRelation {f g : Lp ℝ 2 μ}
    (hfg : AdjointRelation μ p hp hn hmass hsym r C hu hCK hc f g) : R f - f = R g := by
  apply ext_inner_left ℝ
  intro x
  let u : D := ⟨R x,
    (HeatGeneratorMaximality.rightDomain_eq_range μ p hp hn hmass hsym r C hu hCK hc).symm.le
      ⟨x, rfl⟩⟩
  have hv : A u = R x - x := HeatGeneratorMaximality.rightDerivative_unique
    μ p hp hn hmass hsym r C hu
    (HeatGeneratorMaximality.hasRightDerivative_operator μ p hp hn hmass hsym r C hu hCK hc u)
    (HeatResolventEvolution.hasDerivWithinAt_zero μ p hp hn hmass hsym r C hu hCK hc x)
  have he := hfg u
  rw [hv, inner_sub_left] at he
  change inner ℝ (R x) f - inner ℝ x f = inner ℝ (R x) g at he
  rw [HeatLaplaceResolvent.inner_operator μ p hp hn hmass hsym r C hu hc x f,
    HeatLaplaceResolvent.inner_operator μ p hp hn hmass hsym r C hu hc x g] at he
  rw [inner_sub_right]
  exact he

/-- An actual adjoint-related pair satisfies the exact inverse-resolvent equation. -/
theorem resolvent_sub_of_adjointRelation {f g : Lp ℝ 2 μ}
    (hfg : AdjointRelation μ p hp hn hmass hsym r C hu hCK hc f g) : R (f - g) = f := by
  rw [map_sub, ← resolvent_eq_of_adjointRelation μ p hp hn hmass hsym r C hu hCK hc hfg,
    sub_sub_cancel]

/-- The full adjoint relation is precisely the literal original heat right-derivative relation. -/
theorem adjointRelation_iff_rightDerivative (f g : Lp ℝ 2 μ) :
    AdjointRelation μ p hp hn hmass hsym r C hu hCK hc f g ↔
      HeatGeneratorMaximality.HasRightDerivative μ p hp hn hmass hsym r C hu f g := by
  constructor
  · intro hfg
    have he := resolvent_sub_of_adjointRelation μ p hp hn hmass hsym r C hu hCK hc hfg
    have hd := HeatResolventEvolution.hasDerivWithinAt_zero μ p hp hn hmass hsym r C hu hCK hc
      (f - g)
    rw [he, sub_sub_cancel] at hd
    exact hd
  · intro hd
    let fD : HeatResolventGenerator.domain μ p hp hn hmass hsym r C hu hc :=
      ⟨f, HeatGeneratorMaximality.mem_range_of_rightDerivative μ p hp hn hmass hsym r C hu
        hCK hc hd⟩
    have hg : HeatResolventGenerator.operator μ p hp hn hmass hsym r C hu hCK hc fD = g :=
      HeatGeneratorMaximality.rightDerivative_unique μ p hp hn hmass hsym r C hu
        (HeatResolventGenerator.hasDerivWithinAt_zero μ p hp hn hmass hsym r C hu hCK hc fD) hd
    intro u
    let uD : HeatResolventGenerator.domain μ p hp hn hmass hsym r C hu hc :=
      ⟨u, (HeatGeneratorMaximality.rightDomain_eq_range μ p hp hn hmass hsym r C hu hCK hc).le
        u.property⟩
    change inner ℝ (HeatResolventGenerator.operator μ p hp hn hmass hsym r C hu hCK hc uD) f = _
    rw [← hg]
    exact HeatResolventGenerator.inner_operator μ p hp hn hmass hsym r C hu hCK hc uD fD

/-- The literal unbounded adjoint relation has a unique value for each original vector. -/
theorem adjointRelation_unique {f g₁ g₂ : Lp ℝ 2 μ}
    (h₁ : AdjointRelation μ p hp hn hmass hsym r C hu hCK hc f g₁)
    (h₂ : AdjointRelation μ p hp hn hmass hsym r C hu hCK hc f g₂) : g₁ = g₂ :=
  HeatGeneratorMaximality.rightDerivative_unique μ p hp hn hmass hsym r C hu
    ((adjointRelation_iff_rightDerivative μ p hp hn hmass hsym r C hu hCK hc f g₁).mp h₁)
    ((adjointRelation_iff_rightDerivative μ p hp hn hmass hsym r C hu hCK hc f g₂).mp h₂)

/-- The actual existential adjoint domain, defined before any domain equality is applied. -/
def adjointDomain : Submodule ℝ (Lp ℝ 2 μ) where
  carrier := {f | ∃ g, AdjointRelation μ p hp hn hmass hsym r C hu hCK hc f g}
  zero_mem' := ⟨0, by intro u; simp only [inner_zero_right]⟩
  add_mem' := by
    intro f₁ f₂ ⟨g₁, h₁⟩ ⟨g₂, h₂⟩
    refine ⟨g₁ + g₂, ?_⟩
    intro u
    simp only [inner_add_right, h₁ u, h₂ u]
  smul_mem' := by
    intro c f ⟨g, h⟩
    refine ⟨c • g, ?_⟩
    intro u
    simp only [inner_smul_right, h u]

/-- The actual unbounded adjoint domain equals the entire actual right-generator domain. -/
theorem adjointDomain_eq : adjointDomain μ p hp hn hmass hsym r C hu hCK hc = D := by
  ext f
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, (adjointRelation_iff_rightDerivative μ p hp hn hmass hsym r C hu hCK hc f g).mp hg⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, (adjointRelation_iff_rightDerivative μ p hp hn hmass hsym r C hu hCK hc f g).mpr hg⟩

/-- Actual partial adjoint on its existential Hilbert-pairing domain. -/
def adjoint : Lp ℝ 2 μ →ₗ.[ℝ] Lp ℝ 2 μ where
  domain := adjointDomain μ p hp hn hmass hsym r C hu hCK hc
  toFun := (A).toFun.comp
    (Submodule.inclusion (adjointDomain_eq μ p hp hn hmass hsym r C hu hCK hc).le)

/-- The constructed adjoint value satisfies the literal full-domain adjoint relation. -/
theorem adjointRelation_adjoint (f : adjointDomain μ p hp hn hmass hsym r C hu hCK hc) :
    AdjointRelation μ p hp hn hmass hsym r C hu hCK hc f
      (adjoint μ p hp hn hmass hsym r C hu hCK hc f) := by
  apply (adjointRelation_iff_rightDerivative μ p hp hn hmass hsym r C hu hCK hc _ _).mpr
  exact HeatGeneratorMaximality.hasRightDerivative_operator μ p hp hn hmass hsym r C hu hCK hc
    ⟨f, (adjointDomain_eq μ p hp hn hmass hsym r C hu hCK hc).le f.property⟩

/-- Actual unbounded selfadjointness: both full domains and all partial operator values coincide. -/
theorem adjoint_eq_operator : adjoint μ p hp hn hmass hsym r C hu hCK hc = A := by
  apply LinearPMap.ext (adjointDomain_eq μ p hp hn hmass hsym r C hu hCK hc)
  intro f hf hg
  rfl

/-- The partial adjoint's graph is exactly the original full-domain Hilbert adjoint relation. -/
theorem mem_adjoint_graph_iff (q : Lp ℝ 2 μ × Lp ℝ 2 μ) :
    q ∈ (adjoint μ p hp hn hmass hsym r C hu hCK hc).graph ↔
      AdjointRelation μ p hp hn hmass hsym r C hu hCK hc q.1 q.2 := by
  rw [adjoint_eq_operator, HeatGeneratorMaximality.mem_graph_iff,
    adjointRelation_iff_rightDerivative]

end BCCK.HeatGeneratorAdjoint
