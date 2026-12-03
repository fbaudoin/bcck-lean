module

public import BCCK.HeatResolventGenerator
public import Mathlib.Analysis.Calculus.TangentCone.Real

/-! # The actual right-derivative generator domain equals the original resolvent range

The right-derivative domain is defined by the literal original heat orbit.
Applying the actual bounded resolvent to a right derivative and using the
proved weighted-FTC range derivative proves the converse range inclusion.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace BCCK.HeatGeneratorMaximality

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

local notation "P" => HeatL2Decay.evolution μ p hp hn hmass hsym r C hu
local notation "R" => HeatLaplaceResolvent.operator μ p hp hn hmass hsym r C hu hc

/-- Literal existence of the original heat orbit's right derivative at zero. -/
def HasRightDerivative (f a : Lp ℝ 2 μ) : Prop :=
  HasDerivWithinAt (fun t : ℝ ↦ P t f) a (Ici 0) 0

/-- The actual existential right-derivative domain of the original heat evolution. -/
def rightDomain : Submodule ℝ (Lp ℝ 2 μ) where
  carrier := {f | ∃ a, HasRightDerivative μ p hp hn hmass hsym r C hu f a}
  zero_mem' := ⟨0, by simpa only [HasRightDerivative, map_zero] using
    (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : Lp ℝ 2 μ))⟩
  add_mem' := by
    intro f g ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    apply (ha.add hb).congr_of_mem
    · intro t _
      exact map_add (P t) f g
    · exact le_rfl
  smul_mem' := by
    intro c f ⟨a, ha⟩
    refine ⟨c • a, ?_⟩
    apply (ha.const_smul c).congr_of_mem
    · intro t _
      exact map_smul (P t) c f
    · exact le_rfl

/-- The literal right derivative is unique on the genuine nonnegative time neighborhood. -/
theorem rightDerivative_unique {f a b : Lp ℝ 2 μ}
    (ha : HasRightDerivative μ p hp hn hmass hsym r C hu f a)
    (hb : HasRightDerivative μ p hp hn hmass hsym r C hu f b) : a = b := by
  exact (ha.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))).symm.trans
    (hb.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ)))

include hCK hc
/-- Actual bounded-resolvent composition determines every original heat right derivative. -/
theorem resolvent_derivative {f a : Lp ℝ 2 μ}
    (ha : HasRightDerivative μ p hp hn hmass hsym r C hu f a) : R a = R f - f := by
  have hd := (R).hasFDerivAt.comp_hasDerivWithinAt 0 ha
  have he : HasDerivWithinAt (fun t : ℝ ↦ P t (R f)) (R a) (Ici 0) 0 := by
    apply hd.congr_of_mem
    · intro t ht
      exact HeatResolventEvolution.evolution_resolvent_comm μ p hp hn hmass hsym r C hu hCK hc
        t ht f
    · exact le_rfl
  exact rightDerivative_unique μ p hp hn hmass hsym r C hu he
    (HeatResolventEvolution.hasDerivWithinAt_zero μ p hp hn hmass hsym r C hu hCK hc f)

/-- A literal right derivative gives the exact inverse-resolvent equation, not a domain premise. -/
theorem resolvent_sub_derivative {f a : Lp ℝ 2 μ}
    (ha : HasRightDerivative μ p hp hn hmass hsym r C hu f a) : R (f - a) = f := by
  rw [map_sub, resolvent_derivative μ p hp hn hmass hsym r C hu hCK hc ha, sub_sub_cancel]

/-- Every actual right-differentiable original heat vector belongs to the actual resolvent range. -/
theorem mem_range_of_rightDerivative {f a : Lp ℝ 2 μ}
    (ha : HasRightDerivative μ p hp hn hmass hsym r C hu f a) :
    f ∈ HeatResolventGenerator.domain μ p hp hn hmass hsym r C hu hc :=
  ⟨f - a, resolvent_sub_derivative μ p hp hn hmass hsym r C hu hCK hc ha⟩

/-- The literal full right-generator domain equals the constructed resolvent range. -/
theorem rightDomain_eq_range : rightDomain μ p hp hn hmass hsym r C hu =
    HeatResolventGenerator.domain μ p hp hn hmass hsym r C hu hc := by
  ext f
  constructor
  · rintro ⟨a, ha⟩
    exact mem_range_of_rightDerivative μ p hp hn hmass hsym r C hu hCK hc ha
  · intro hf
    exact ⟨HeatResolventGenerator.operator μ p hp hn hmass hsym r C hu hCK hc ⟨f, hf⟩,
      HeatResolventGenerator.hasDerivWithinAt_zero μ p hp hn hmass hsym r C hu hCK hc ⟨f, hf⟩⟩

/-- The full actual right-generator, on its literal existential right-derivative domain. -/
def operator : Lp ℝ 2 μ →ₗ.[ℝ] Lp ℝ 2 μ where
  domain := rightDomain μ p hp hn hmass hsym r C hu
  toFun := (HeatResolventGenerator.operator μ p hp hn hmass hsym r C hu hCK hc).toFun.comp
    (Submodule.inclusion (rightDomain_eq_range μ p hp hn hmass hsym r C hu hCK hc).le)

/-- The actual right-generator value is the literal original heat right derivative. -/
theorem hasRightDerivative_operator (u : rightDomain μ p hp hn hmass hsym r C hu) :
    HasRightDerivative μ p hp hn hmass hsym r C hu u
      (operator μ p hp hn hmass hsym r C hu hCK hc u) := by
  exact HeatResolventGenerator.hasDerivWithinAt_zero μ p hp hn hmass hsym r C hu hCK hc
    ⟨u, (rightDomain_eq_range μ p hp hn hmass hsym r C hu hCK hc).le u.property⟩

/-- Exact equality of the full actual right-generator with the constructed range operator. -/
theorem operator_eq_rangeOperator : operator μ p hp hn hmass hsym r C hu hCK hc =
    HeatResolventGenerator.operator μ p hp hn hmass hsym r C hu hCK hc := by
  apply LinearPMap.ext (rightDomain_eq_range μ p hp hn hmass hsym r C hu hCK hc)
  intro f hf hg
  rfl

/-- The actual generator graph is precisely the literal right-derivative relation. -/
theorem mem_graph_iff (q : Lp ℝ 2 μ × Lp ℝ 2 μ) :
    q ∈ (operator μ p hp hn hmass hsym r C hu hCK hc).graph ↔
      HasRightDerivative μ p hp hn hmass hsym r C hu q.1 q.2 := by
  constructor
  · intro hq
    obtain ⟨u, hx, hy⟩ := (LinearPMap.mem_graph_iff _).mp hq
    have hd := hasRightDerivative_operator μ p hp hn hmass hsym r C hu hCK hc u
    rw [hx, hy] at hd
    exact hd
  · intro hd
    let u : rightDomain μ p hp hn hmass hsym r C hu := ⟨q.1, ⟨q.2, hd⟩⟩
    apply (LinearPMap.mem_graph_iff _).mpr
    refine ⟨u, rfl, ?_⟩
    exact rightDerivative_unique μ p hp hn hmass hsym r C hu
      (hasRightDerivative_operator μ p hp hn hmass hsym r C hu hCK hc u) hd

/-- The full actual right-generator is closed, by its proved exact resolvent characterization. -/
theorem isClosed_operator : (operator μ p hp hn hmass hsym r C hu hCK hc).IsClosed := by
  rw [operator_eq_rangeOperator]
  exact HeatResolventGenerator.isClosed_operator μ p hp hn hmass hsym r C hu hCK hc

/-- The full actual existential right-derivative domain is dense in original L². -/
theorem dense_rightDomain : Dense (rightDomain μ p hp hn hmass hsym r C hu : Set (Lp ℝ 2 μ)) := by
  rw [rightDomain_eq_range μ p hp hn hmass hsym r C hu hCK hc]
  exact HeatResolventGenerator.dense_domain μ p hp hn hmass hsym r C hu hCK hc

/-- Every partial linear operator of actual heat right derivatives extends to this operator. -/
theorem le_operator_of_rightDerivative (B : Lp ℝ 2 μ →ₗ.[ℝ] Lp ℝ 2 μ)
    (hB : ∀ u : B.domain, HasRightDerivative μ p hp hn hmass hsym r C hu u (B u)) :
    B ≤ operator μ p hp hn hmass hsym r C hu hCK hc := by
  constructor
  · intro f hf
    exact ⟨B ⟨f, hf⟩, hB ⟨f, hf⟩⟩
  · intro u v huv
    apply rightDerivative_unique μ p hp hn hmass hsym r C hu
    · exact hB u
    · have hd := hasRightDerivative_operator μ p hp hn hmass hsym r C hu hCK hc v
      rw [← huv] at hd
      exact hd

end BCCK.HeatGeneratorMaximality
