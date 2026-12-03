module

public import BCCK.EuclideanHolder

/-! # The exact strict white Hölder ranges for the original one-dimensional Euclidean solution -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanWhiteHolder

open EuclideanGaussianHeat EuclideanGaussianSource EuclideanGaussianSemigroup
open EuclideanSourceGeometry (coefficient_pos volume_ball)

local notation "X" => Space 1
local notation "μ" => (volume : Measure (Space 1))
local notation "p" => sourceKernel 1
local notation "a" => EuclideanSourceGeometry.coefficient 1
local notation "c" => (subgaussian 1).choose
local notation "C" => upperConstant 1
local notation "k" => properties 1

local notation "bounds" => EuclideanHolder.heat_bounds 1

theorem diagonal_upper : ∀ t > 0, ∀ x : X, p t x x ≤ C*t^(-((1:ℝ)/2)) := by
  intro t ht x
  simpa only [Nat.cast_one,neg_div] using uniform_upper 1 t ht x x

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] {ι : Type*}

/-- The original white mild field on the Euclidean line has a single jointly
continuous modification with all strict local orders below one quarter in
time and one half in space. The bounded initial datum may be signed. -/
theorem white (β : ℝ) (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)
    (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
    (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ)) :
    ∃ V : HolderExhaustion.Domain X → Ω → ℝ, Measurable (Function.uncurry V) ∧
      (∀ s, V s =ᵐ[P] (fun ω ↦ WhiteChaosConvolution.coefficient μ p
        (properties 1).measurable (properties 1).nonneg (properties 1).mass
        (properties 1).symmetric (properties 1).chapman ((1:ℝ)/2) C diagonal_upper
        (by norm_num) (bounds).2.1.le β u₀ h₀ hb D basis (((s.1:ℝ),ω),s.2))) ∧
      ∀ᵐ ω ∂P, Continuous (fun s ↦ V s ω) ∧
        ∀ lo hi R : ℝ, 0 < lo → ∀ x₀ : X, ∀ δt δx : ℝ,
          0 < δt → δt < 1/4 → 0 < δx → δx < 1/2 →
          ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : HolderExhaustion.Domain X, lo ≤ (s.1:ℝ) → (s.1:ℝ) ≤ hi →
            dist s.2 x₀ ≤ R → lo ≤ (t.1:ℝ) → (t.1:ℝ) ≤ hi → dist t.2 x₀ ≤ R →
            |V s ω - V t ω| ≤ K*(|(s.1:ℝ)-(t.1:ℝ)|^δt + dist s.2 t.2^δx) := by
  have h := SourceWhiteHolder.exists_modification μ (0:X) 1 2 a a
    one_pos (by norm_num) (by norm_num) (coefficient_pos 1)
    (fun x R hR ↦ by simpa only [Nat.cast_one] using (volume_ball 1 x R hR).ge)
    (fun x R hR ↦ by simpa only [Nat.cast_one] using (volume_ball 1 x R hR).le)
    p k (semigroup 1) 1 c C one_pos (bounds).1 (bounds).2.1
    (fun t ht x z ↦ by simpa only [neg_div, Nat.cast_one] using ((bounds).2.2 t ht x z).1)
    (fun t ht x z ↦ by simpa only [neg_div, Nat.cast_one] using ((bounds).2.2 t ht x z).2)
    1 1 one_pos le_rfl one_pos (EuclideanGaussianWeakBakry.estimate 1) β u₀ h₀ hb D basis
  simpa only [EuclideanSourceExponents.white_exponents.1,
    EuclideanSourceExponents.white_exponents.2] using h

end BCCK.EuclideanWhiteHolder
