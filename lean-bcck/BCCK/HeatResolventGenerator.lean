module

public import BCCK.HeatResolventEvolution
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Topology.Algebra.Module.LinearPMap

/-! # A closed densely defined operator on the actual original heat resolvent range

The domain is the actual range of the constructed injective Laplace resolvent.
Its inverse and the partial operator A(u)=u-R⁻¹u are constructed as linear maps.
The actual heat right derivative equals A on this domain. Equality with the
entire semigroup-generator domain is not assumed or claimed.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace BCCK.HeatResolventGenerator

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

/-- The actual submodule range of the actual original heat Laplace resolvent. -/
def domain : Submodule ℝ (Lp ℝ 2 μ) := (R).range

/-- Injectivity constructs a genuine linear equivalence onto the actual resolvent range. -/
def rangeEquiv : Lp ℝ 2 μ ≃ₗ[ℝ] domain μ p hp hn hmass hsym r C hu hc :=
  LinearEquiv.ofInjective (R).toLinearMap
    (HeatLaplaceResolvent.injective_operator μ p hp hn hmass hsym r C hu hCK hc)

/-- Actual inverse on the actual resolvent range, without a continuity or boundedness assertion. -/
def preimage : domain μ p hp hn hmass hsym r C hu hc →ₗ[ℝ] Lp ℝ 2 μ :=
  (rangeEquiv μ p hp hn hmass hsym r C hu hCK hc).symm.toLinearMap

/-- Applying the actual resolvent to its constructed inverse recovers the original range vector. -/
theorem resolvent_preimage (u : domain μ p hp hn hmass hsym r C hu hc) :
    R (preimage μ p hp hn hmass hsym r C hu hCK hc u) = (u : Lp ℝ 2 μ) := by
  exact LinearEquiv.ofInjective_symm_apply (R).toLinearMap u

/-- The constructed inverse recovers each original resolvent preimage exactly. -/
theorem preimage_resolvent (f : Lp ℝ 2 μ) :
    preimage μ p hp hn hmass hsym r C hu hCK hc ⟨R f, ⟨f, rfl⟩⟩ = f := by
  exact (rangeEquiv μ p hp hn hmass hsym r C hu hCK hc).symm_apply_apply f

/-- A genuine partial linear operator on the actual range, with the nonpositive-generator sign. -/
def operator : Lp ℝ 2 μ →ₗ.[ℝ] Lp ℝ 2 μ where
  domain := domain μ p hp hn hmass hsym r C hu hc
  toFun := (domain μ p hp hn hmass hsym r C hu hc).subtype -
    preimage μ p hp hn hmass hsym r C hu hCK hc

/-- The partial operator's value is the actual difference u-R⁻¹u. -/
theorem operator_apply (u : domain μ p hp hn hmass hsym r C hu hc) :
    operator μ p hp hn hmass hsym r C hu hCK hc u =
      (u : Lp ℝ 2 μ) - preimage μ p hp hn hmass hsym r C hu hCK hc u := rfl

/-- The partial operator's graph is the literal bounded-resolvent equation R(x-y)=x. -/
theorem mem_graph_iff (q : Lp ℝ 2 μ × Lp ℝ 2 μ) :
    q ∈ (operator μ p hp hn hmass hsym r C hu hCK hc).graph ↔ R (q.1 - q.2) = q.1 := by
  constructor
  · intro hq
    obtain ⟨u, hux, huv⟩ := (LinearPMap.mem_graph_iff _).mp hq
    rw [← hux, ← huv]
    change R ((u : Lp ℝ 2 μ) - ((u : Lp ℝ 2 μ) -
      preimage μ p hp hn hmass hsym r C hu hCK hc u)) = (u : Lp ℝ 2 μ)
    rw [sub_sub_cancel]
    exact resolvent_preimage μ p hp hn hmass hsym r C hu hCK hc u
  · intro hq
    let u : domain μ p hp hn hmass hsym r C hu hc := ⟨q.1, ⟨q.1 - q.2, hq⟩⟩
    apply (LinearPMap.mem_graph_iff _).mpr
    refine ⟨u, rfl, ?_⟩
    have he : preimage μ p hp hn hmass hsym r C hu hCK hc u = q.1 - q.2 := by
      apply HeatLaplaceResolvent.injective_operator μ p hp hn hmass hsym r C hu hCK hc
      rw [resolvent_preimage]
      exact hq.symm
    rw [operator_apply, he]
    exact sub_sub_cancel _ _

/-- The actual partially defined operator has a closed graph in original L²×L². -/
theorem isClosed_operator : (operator μ p hp hn hmass hsym r C hu hCK hc).IsClosed := by
  have he : ((operator μ p hp hn hmass hsym r C hu hCK hc).graph :
      Set (Lp ℝ 2 μ × Lp ℝ 2 μ)) = {q | R (q.1 - q.2) = q.1} := by
    ext q
    exact mem_graph_iff μ p hp hn hmass hsym r C hu hCK hc q
  unfold LinearPMap.IsClosed
  rw [he]
  exact isClosed_eq ((R).continuous.comp (continuous_fst.sub continuous_snd)) continuous_fst

include hCK in
/-- The actual partial operator domain is dense, as proved from original heat C0 and CK. -/
theorem dense_domain : Dense (domain μ p hp hn hmass hsym r C hu hc : Set (Lp ℝ 2 μ)) :=
  HeatLaplaceResolvent.denseRange_operator μ p hp hn hmass hsym r C hu hCK hc

/-- Original heat has the actual partial-operator value as right derivative on this domain. -/
theorem hasDerivWithinAt_zero (u : domain μ p hp hn hmass hsym r C hu hc) :
    HasDerivWithinAt (fun t : ℝ ↦ P t u)
      (operator μ p hp hn hmass hsym r C hu hCK hc u) (Ici 0) 0 := by
  have hd := HeatResolventEvolution.hasDerivWithinAt_zero μ p hp hn hmass hsym r C hu hCK hc
    (preimage μ p hp hn hmass hsym r C hu hCK hc u)
  rw [resolvent_preimage] at hd
  exact hd

include hCK in
/-- The actual resolvent-range domain is preserved by every original nonnegative heat time. -/
theorem evolution_mem_domain (t : ℝ) (ht : 0 ≤ t)
    (u : domain μ p hp hn hmass hsym r C hu hc) :
    P t u ∈ domain μ p hp hn hmass hsym r C hu hc := by
  refine ⟨P t (preimage μ p hp hn hmass hsym r C hu hCK hc u), ?_⟩
  change R (P t (preimage μ p hp hn hmass hsym r C hu hCK hc u)) = P t u
  rw [← HeatResolventEvolution.evolution_resolvent_comm μ p hp hn hmass hsym r C hu hCK hc
    t ht, resolvent_preimage]

/-- At every nonnegative time the actual range orbit derivative is P_t applied to this operator. -/
theorem hasDerivWithinAt_evolution (t : ℝ) (ht : 0 ≤ t)
    (u : domain μ p hp hn hmass hsym r C hu hc) :
    HasDerivWithinAt (fun s : ℝ ↦ P s u)
      (P t (operator μ p hp hn hmass hsym r C hu hCK hc u)) (Ici 0) t := by
  have hd := HeatResolventEvolution.hasDerivWithinAt_evolution_resolvent
    μ p hp hn hmass hsym r C hu hCK hc t ht
    (preimage μ p hp hn hmass hsym r C hu hCK hc u)
  rw [resolvent_preimage] at hd
  rw [operator_apply, map_sub]
  exact hd

/-- The actual partial operator is symmetric on its actual dense resolvent-range domain. -/
theorem inner_operator (u v : domain μ p hp hn hmass hsym r C hu hc) :
    inner ℝ (operator μ p hp hn hmass hsym r C hu hCK hc u) (v : Lp ℝ 2 μ) =
      inner ℝ (u : Lp ℝ 2 μ) (operator μ p hp hn hmass hsym r C hu hCK hc v) := by
  rw [operator_apply, operator_apply, inner_sub_left, inner_sub_right]
  congr 1
  have he := HeatLaplaceResolvent.inner_operator μ p hp hn hmass hsym r C hu hc
    (preimage μ p hp hn hmass hsym r C hu hCK hc u)
    (preimage μ p hp hn hmass hsym r C hu hCK hc v)
  rw [resolvent_preimage, resolvent_preimage] at he
  exact he.symm

end BCCK.HeatResolventGenerator
