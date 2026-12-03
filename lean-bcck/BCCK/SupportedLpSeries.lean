module
public import BCCK.ShiftedWienerSupport
public import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! # Actual lift of original square-integrable section series to a supported noise subspace -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace BCCK.SupportedLpSeries

variable {A Ω : Type*} [MeasurableSpace A] [m₀ : MeasurableSpace Ω]
  (P : Measure Ω) (m : MeasurableSpace Ω)
local notation "F" => @lpMeas Ω ℝ ℝ _ _ _ m m₀ 2 P
local notation "L" => @Lp Ω ℝ m₀ _ 2 P

/-- The actual lift to a measurable-subspace class retains original strong measurability. -/
theorem stronglyMeasurable_lift (f : A → L) (hf : StronglyMeasurable f) (hs : ∀ a, f a ∈ F) :
    StronglyMeasurable (fun a ↦ (⟨f a,hs a⟩ : F)) :=
  (Embedding.comp_stronglyMeasurable_iff Topology.IsEmbedding.subtypeVal).mp hf

/-- Convergence of the actual original representatives lifts to the genuine measurable subspace. -/
theorem hasSum_lift (f : ℕ → L) (u : L) (hf : ∀ n, f n ∈ F) (hu : u ∈ F) (hs : HasSum f u) :
    HasSum (fun n ↦ (⟨f n,hf n⟩ : F)) (⟨u,hu⟩ : F) := by
  apply tendsto_subtype_rng.mpr
  simpa only [HasSum, Submodule.coe_sum] using hs
end BCCK.SupportedLpSeries
