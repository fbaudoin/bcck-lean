module

public import BCCK.CitedGhosalLin

/-! Corollaries for a Lyapunov family expressed in terms of actual flat-data white solution moments. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal Topology

noncomputable section

namespace BCCK.CitedGhosalLin

open EuclideanGaussianHeat EuclideanGaussianSource

local notation "X" => Space 1
local notation "μ" => (volume : Measure X)
local notation "p" => sourceKernel 1
local notation "k" => properties 1

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [Q.IsComplete]
  {β : ℝ} {D : IsonormalData.Data (Lp ℝ 2 μ) Ω Q} {ι : Type*}
  {basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ)}
  {u : WhiteMildCompetitor.Solution μ p (k).measurable D basis (fun _ ↦ 1) β}
  {x : X} {Λ : ℝ → ℝ}

/-- The white flat-data moment rate family at the fixed point `x`. -/
def IsRateFamily
    (u : WhiteMildCompetitor.Solution μ p (k).measurable D basis (fun _ ↦ 1) β)
    (x : X) (Λ : ℝ → ℝ) : Prop :=
  ∀ q > 1, Tendsto (fun t : ℝ ↦ Real.log (∫ ω, u.value ((t.toNNReal,x),ω)^q ∂Q)/t)
    atTop (𝓝 (Λ q))

/-- The external theorem identifies the actual rate with the flat-data polynomial. -/
theorem actualRate_eq (H : Hypothesis β D basis) (hΛ : IsRateFamily u x Λ)
    {q : ℝ} (hq : 1 < q) : Λ q = flatRate β q :=
  tendsto_nhds_unique (hΛ q hq) (H u x q hq)

/-- The limit near one is stated for rates of the actual solution. -/
theorem actualRate_tendsto_near_one (H : Hypothesis β D basis) (hΛ : IsRateFamily u x Λ) :
    Tendsto (fun q ↦ Λ q/(q-1)) (𝓝[>] 1) (𝓝 (β^4/24)) := by
  refine (tendsto_near_one β).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [actualRate_eq H hΛ hq]

/-- At fixed nonzero coupling the actual solution rules out the uniform extension. -/
theorem actualRate_no_uniform_upper (H : Hypothesis β D basis) (hΛ : IsRateFamily u x Λ)
    (hβ : β ≠ 0) :
    ¬ ∃ C : ℝ, ∀ q ∈ Ioo (1:ℝ) 2, Λ q ≤ C*q*(β^2*(q-1))^(2:ℝ) := by
  rintro ⟨C, hC⟩
  apply no_uniform_upper β hβ
  refine ⟨C, fun q hq ↦ ?_⟩
  rw [← actualRate_eq H hΛ hq.1]
  exact hC q hq

/-- The interpolation comparison uses the actual first-order and second-order scale. -/
theorem actualRate_interpolation_order (H : Hypothesis β D basis)
    (hΛ : IsRateFamily u x Λ) {q : ℝ} (hq : q ∈ Ioo (1:ℝ) 2) :
    β^4/24*(q-1) ≤ Λ q ∧ Λ q ≤ (q-1)*Λ 2 := by
  rw [actualRate_eq H hΛ hq.1, actualRate_eq H hΛ one_lt_two]
  exact interpolation_order β q hq

end BCCK.CitedGhosalLin
