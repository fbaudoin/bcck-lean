module
public import BCCK.OriginalHeatEnergy
/-! # Actual continuous compact interior core of the GIVEN original heat energy

An original energy vector belongs precisely when its genuine original L²
class has a continuous representative vanishing outside a compact subset of
the open ball. Zero, sums and real multiples preserve this actual condition,
yielding a genuine linear submodule. No target part-domain or core-density
hypothesis is supplied. Energy closure and killed inclusion are separate proofs.
-/

@[expose] public section
open MeasureTheory Set UniformSpace
open scoped Topology NNReal InnerProductSpace
noncomputable section
namespace BCCK.OriginalCompactCore
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p) (z : X) (R : ℝ)
local notation "F" => OriginalHeatEnergy.Space μ p hp hn hmass hsym r C hu s
local notation "j" => OriginalHeatEnergy.inclusion μ p hp hn hmass hsym r C hu s

/-- A true continuous compact interior representative of the original L² energy vector. -/
def Property (u : F) : Prop := ∃ A : Set X, IsCompact A ∧ A ⊆ Metric.ball z R ∧
  ∃ f : X → ℝ, Continuous f ∧ ∃ hf : MemLp f 2 μ,
    (∀ v, v ∉ A → f v = 0) ∧ j u = hf.toLp f
local notation "P" => Property μ p hp hn hmass hsym r C hu s z R

/-- The zero core vector uses the actual empty compact set. -/
theorem zero_property : P 0 := by
  refine ⟨∅,isCompact_empty,empty_subset _,0,continuous_const,MemLp.zero,?_,?_⟩
  · intro v _; rfl
  · simp only [map_zero,MemLp.toLp_zero]

/-- The actual sum is represented on the compact union, with the original L² class. -/
theorem add_property {u v : F} (huP : P u) (hvP : P v) : P (u+v) := by
  obtain ⟨A,hAc,hAb,f,hfc,hf,hfz,hfr⟩ := huP
  obtain ⟨B,hBc,hBb,g,hgc,hg,hgz,hgr⟩ := hvP
  refine ⟨A∪B,hAc.union hBc,union_subset hAb hBb,f+g,hfc.add hgc,hf.add hg,?_,?_⟩
  · intro x hx
    have hAf : x ∉ A := fun h ↦ hx (Or.inl h)
    have hBf : x ∉ B := fun h ↦ hx (Or.inr h)
    simp only [Pi.add_apply,hfz x hAf,hgz x hBf,add_zero]
  · rw [map_add,hfr,hgr,MemLp.toLp_add]

/-- Real scalar multiplication preserves the same honest compact interior support. -/
theorem smul_property (a : ℝ) {u : F} (huP : P u) : P (a • u) := by
  obtain ⟨A,hAc,hAb,f,hfc,hf,hfz,hfr⟩ := huP
  refine ⟨A,hAc,hAb,a • f,hfc.const_smul a,hf.const_smul a,?_,?_⟩
  · intro x hx
    simp only [Pi.smul_apply,hfz x hx,smul_zero]
  · rw [map_smul,hfr,MemLp.toLp_const_smul]

/-- The actual original continuous compact interior energy core. -/
def core : Submodule ℝ F where
  carrier := {u | P u}
  zero_mem' := zero_property μ p hp hn hmass hsym r C hu s z R
  add_mem' := fun huP hvP ↦ add_property μ p hp hn hmass hsym r C hu s z R huP hvP
  smul_mem' := fun a _ huP ↦ smul_property μ p hp hn hmass hsym r C hu s z R a huP

/-- Membership is exactly the literal original compact-continuous representative condition. -/
theorem mem_core_iff (u : F) :
    u ∈ core μ p hp hn hmass hsym r C hu s z R ↔ P u := Iff.rfl
end BCCK.OriginalCompactCore
