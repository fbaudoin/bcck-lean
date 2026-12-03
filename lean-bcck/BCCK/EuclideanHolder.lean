module
public import BCCK.EuclideanGaussianWeakBakry
public import BCCK.EuclideanSourceExponents
public import BCCK.EuclideanGaussianSemigroup
public import BCCK.SourceColoredHolder
public import BCCK.SourceWhiteHolder

/-! # The exact strict Hölder ranges for the original Euclidean mild solutions -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanHolder

open EuclideanGaussianHeat EuclideanGaussianSource EuclideanGaussianSemigroup
open EuclideanSourceGeometry (coefficient_pos volume_ball)

variable (n : ℕ)
local notation "Xₙ" => Space n
local notation "νₙ" => (volume : Measure (Space n))
local notation "p" => sourceKernel n
local notation "k" => (properties n)
local notation "a" => EuclideanSourceGeometry.coefficient n
local notation "c" => (subgaussian n).choose
local notation "C" => upperConstant n
local notation "ρ" => (n:ℝ)/2

theorem heat_bounds :
    0 < c ∧ 0 < C ∧ ∀ t > 0, ∀ x z : Xₙ,
      c*t^(-ρ)*Real.exp (-(C*(dist x z^(2:ℝ)/t)^(1:ℝ))) ≤ p t x z ∧
      p t x z ≤ C*t^(-ρ)*Real.exp (-(c*(dist x z^(2:ℝ)/t)^(1:ℝ))) := by
  obtain ⟨hc,hC,h⟩ := (subgaussian n).choose_spec.choose_spec
  refine ⟨hc,hC,fun t ht x z ↦ ?_⟩
  simpa only [upperConstant, sourceKernel, PositiveTimeHeat.zeroExtend_of_pos _ ht, neg_div,
    show (1:ℝ)/(2-1)=1 by norm_num] using h t ht x z

theorem colored_subcritical (α : ℝ) (ha : Parameters.Admissible n 2 α) :
    2*α < ρ := ((Parameters.admissible_iff (by norm_num : (0:ℝ) < 2)).mp ha).2.1

theorem colored_dalang (α : ℝ) (ha : Parameters.Admissible n 2 α) :
    0 < 1+2*α-ρ := sub_pos.mpr ((Parameters.admissible_iff (by norm_num : (0:ℝ) < 2)).mp ha).2.2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] {ι : Type*}

/-- The original colored Euclidean solution admits a common almost-sure local
Hölder modification at every strict time and space order in the source. -/
theorem colored (hn : 0 < n) (α : ℝ) (hα : 0 < α) (ha : Parameters.Admissible n 2 α)
    (β : ℝ) (u₀ : Xₙ → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ νₙ)
    (D : IsonormalData.Data (RieszSobolev.Sobolev νₙ α p (k).measurable) Ω P)
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev νₙ α p (k).measurable))) :
    ∃ V : HolderExhaustion.Domain Xₙ → Ω → ℝ, Measurable (Function.uncurry V) ∧
      (∀ s, V s =ᵐ[P] (fun ω ↦ ColoredChaosConvolution.coefficient νₙ p k ρ C
        (uniform_upper n) α hα (colored_subcritical n α ha) (heat_bounds n).2.1.le
        (colored_dalang n α ha) u₀ h₀ hb β D basis (((s.1:ℝ),ω),s.2))) ∧
      ∀ᵐ ω ∂P, Continuous (fun s ↦ V s ω) ∧
        ∀ lo hi R : ℝ, 0 < lo → ∀ x₀ : Xₙ, ∀ δt δx : ℝ,
          0 < δt → δt < (2+4*α-n)/4 → 0 < δx → δx < (2+4*α-n)/2 →
          ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : HolderExhaustion.Domain Xₙ, lo ≤ (s.1:ℝ) → (s.1:ℝ) ≤ hi →
            dist s.2 x₀ ≤ R → lo ≤ (t.1:ℝ) → (t.1:ℝ) ≤ hi → dist t.2 x₀ ≤ R →
            |V s ω - V t ω| ≤ K*(|(s.1:ℝ)-(t.1:ℝ)|^δt + dist s.2 t.2^δx) := by
  have h := SourceColoredHolder.exists_modification (P := P) (ι := ι) νₙ (0:Xₙ) n 2 a a
    (by exact_mod_cast hn) (by norm_num) (coefficient_pos n)
    (fun x R hR ↦ (volume_ball n x R hR).ge) (fun x R hR ↦ (volume_ball n x R hR).le)
    p k (semigroup n) 1 c C one_pos (heat_bounds n).1 (heat_bounds n).2.1
    (fun t ht x z ↦ ((heat_bounds n).2.2 t ht x z).1)
    (fun t ht x z ↦ ((heat_bounds n).2.2 t ht x z).2)
    α hα (colored_subcritical n α ha) (colored_dalang n α ha)
    1 1 one_pos le_rfl one_pos (EuclideanGaussianWeakBakry.estimate n) β u₀ h₀ hb
  have hh := h D basis
  simpa only [EuclideanSourceExponents.colored_time n α,EuclideanSourceExponents.colored_space n α ha] using hh

end BCCK.EuclideanHolder
