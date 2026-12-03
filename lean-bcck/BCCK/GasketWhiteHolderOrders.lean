module

public import BCCK.GasketCanonicalHolder

/-! # The white-noise Hölder orders in the original gasket metric -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal BCCK.GasketDilationSpace

noncomputable section

set_option quotPrecheck false

namespace BCCK.GasketWhiteHolderOrders

open GasketDilationSpace GasketNormalizedMeasure GasketDimensions GasketCanonicalHolder
open GasketIntrinsicMetric

local notation "H" => GasketSourceHeatData.kernelProperties
local notation "μ" => normalized
local notation "p" => GasketCanonicalHeat.kernel
local notation "T" => HolderExhaustion.Domain Space

theorem time_eq : HolderSourceExponents.time 0 walk hausdorff = (walk-hausdorff)/(2*walk) := by
  simp [HolderSourceExponents.time]

theorem space_eq : HolderSourceExponents.space 0 walk hausdorff (walk-hausdorff) =
    (walk-hausdorff)/2 := by
  have h : (walk-hausdorff)/2 ≤ walk-hausdorff := by linarith [hausdorff_lt_walk]
  simpa only [HolderSourceExponents.space, mul_zero, add_zero, one_mul] using min_eq_right h

local instance : SigmaFinite μ := GasketNormalizedMeasure.sigmaFinite

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] {ι : Type*}
  (β : ℝ) (f : Space → ℝ) (hf : Measurable f) (hfb : MemLp f ∞ μ)
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

local notation "u" => fun (s : T) ω ↦ WhiteChaosConvolution.coefficient
  μ p (H).measurable (H).nonneg (H).mass (H).symmetric (H).chapman (hausdorff / walk) upperConstant
  (fun t ht x ↦ heat_uniform t ht x x) ratio_lt_one bound_spec.2.1.le β f hf hfb
  D basis (((s.1:ℝ),ω),s.2)

/-- The same modification of the original white field has both dimensional
orders, simultaneously in every positive-time intrinsic gasket cylinder. -/
theorem modification :
    ∃ V : T → Ω → ℝ, Measurable (Function.uncurry V) ∧ (∀ s, V s =ᵐ[P] u s) ∧
      ∀ᵐ ω ∂P, Continuous (fun s ↦ V s ω) ∧
        ∀ a b R : ℝ, 0 < a → ∀ x₀ : Space, ∀ δt δx : ℝ,
          0 < δt → δt < (walk-hausdorff)/(2*walk) →
          0 < δx → δx < (walk-hausdorff)/2 →
          ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : T, a ≤ (s.1:ℝ) → (s.1:ℝ) ≤ b →
            distance s.2 x₀ ≤ R → a ≤ (t.1:ℝ) → (t.1:ℝ) ≤ b →
            distance t.2 x₀ ≤ R →
            |V s ω-V t ω| ≤ K*(|(s.1:ℝ)-(t.1:ℝ)|^δt + distance s.2 t.2^δx) := by
  simpa only [GasketHolderTransport.property, ← time_holder, ← spatial_holder, time_eq, space_eq]
    using white_modification β f hf hfb D basis

end BCCK.GasketWhiteHolderOrders
