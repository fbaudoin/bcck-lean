module
public import BCCK.GasketHolderInputs

/-! # Applying the exact source thresholds on the intrinsic gasket cylinders -/

@[expose] public section
open MeasureTheory Filter
open scoped BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketHolderTransport
open GasketDilationSpace GasketDimensions GasketIntrinsicMetric

local notation "T" => HolderExhaustion.Domain Space

/-- The actual logarithmic thresholds and original shortest-path distance. -/
def property {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (α : ℝ) (u : T → Ω → ℝ) : Prop :=
  ∃ V : T → Ω → ℝ, Measurable (Function.uncurry V) ∧ (∀ s, V s =ᵐ[P] u s) ∧
    ∀ᵐ ω ∂P, Continuous (fun s ↦ V s ω) ∧
      ∀ a b R : ℝ, 0 < a → ∀ x₀ : Space, ∀ δt δx : ℝ,
        0 < δt → δt < ((1+2*α)*Real.log 5-Real.log 3)/(2*Real.log 5) →
        0 < δx → δx < min (Real.log (5/3)/Real.log 2)
          (((1+2*α)*Real.log 5-Real.log 3)/(2*Real.log 2)) →
        ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : T, a ≤ (s.1:ℝ) → (s.1:ℝ) ≤ b →
          distance s.2 x₀ ≤ R → a ≤ (t.1:ℝ) → (t.1:ℝ) ≤ b → distance t.2 x₀ ≤ R →
          |V s ω-V t ω| ≤ K*(|(s.1:ℝ)-(t.1:ℝ)|^δt + distance s.2 t.2^δx)

theorem of_euclidean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (α : ℝ) (u : T → Ω → ℝ)
    (h : ∃ V : T → Ω → ℝ, Measurable (Function.uncurry V) ∧ (∀ s, V s =ᵐ[P] u s) ∧
      ∀ᵐ ω ∂P, Continuous (fun s ↦ V s ω) ∧
        ∀ a b R : ℝ, 0 < a → ∀ x₀ : Space, ∀ δt δx : ℝ,
          0 < δt → δt < HolderSourceExponents.time α walk hausdorff →
          0 < δx → δx < HolderSourceExponents.space α walk hausdorff (walk-hausdorff) →
          ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : T, a ≤ (s.1:ℝ) → (s.1:ℝ) ≤ b →
            dist s.2 x₀ ≤ R → a ≤ (t.1:ℝ) → (t.1:ℝ) ≤ b → dist t.2 x₀ ≤ R →
            |V s ω-V t ω| ≤ K*(|(s.1:ℝ)-(t.1:ℝ)|^δt + dist s.2 t.2^δx)) :
    property P α u := by
  obtain ⟨V,hV,hMod,h⟩ := h
  refine ⟨V,hV,hMod,?_⟩
  filter_upwards [h] with ω hω
  refine ⟨hω.1,fun a b R ha x₀ δt δx ht ht' hx hx' ↦ ?_⟩
  rw [← time_holder α] at ht'
  rw [← spatial_holder α] at hx'
  obtain ⟨K,hK,hBound⟩ := hω.2 a b R ha x₀ δt δx ht ht' hx hx'
  refine ⟨K,hK,fun s t hs₁ hs₂ hs₃ ht₁ ht₂ ht₃ ↦ ?_⟩
  apply (hBound s t hs₁ hs₂ ((euclidean_le _ _).trans hs₃) ht₁ ht₂
    ((euclidean_le _ _).trans ht₃)).trans
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (Real.rpow_le_rpow dist_nonneg (euclidean_le _ _) hx.le) _) hK

end BCCK.GasketHolderTransport
