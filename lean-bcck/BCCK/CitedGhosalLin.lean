module
public import BCCK.EuclideanWhiteFlatRateTwo

/-! # The one-dimensional white example after Theorem D (cited input, scope decision A)

For `X = ℝ`, `α = 0` and `u₀ ≡ 1`, the paper quotes Ghosal and Lin
[Ann. Inst. Henri Poincaré Probab. Stat. 59 (2023), Theorem 1.1], rescaled to the
generator `Δ`: `λ_p(β) = β⁴(p³ - p)/48` for real `p > 1`. Under scope decision A this
statement enters as the explicit hypothesis `Hypothesis`. Everything the paper derives
from it is proved here:

* consistency with the order-two rate proved in Lean (`EuclideanWhiteFlatRateTwo.rate`),
  which fixes the normalization independently at `p = 2`;
* `λ_p ∼ β⁴(p-1)/24` as `p ↓ 1`;
* no single constant extends the `p ≥ 2` upper bound of Theorem D, whose exponent here is
  `d_w/((1+2α)d_w-d_h) = 2`, to all `1 < p < 2`;
* the interpolation bound `λ_p ≤ (p-1) λ_2` has the correct order `p - 1` on `(1,2)`.
-/

@[expose] public section
open Filter MeasureTheory Set
open scoped NNReal Topology
noncomputable section

namespace BCCK.CitedGhosalLin

/-- The cited exact rate, in the paper's normalization. -/
def flatRate (β q : ℝ) : ℝ := β^4*(q^3-q)/48

theorem flatRate_two (β : ℝ) : flatRate β 2 = β^4/8 := by
  unfold flatRate; ring

theorem flatRate_factor (β q : ℝ) : flatRate β q = β^4*(q-1)*(q*(q+1))/48 := by
  unfold flatRate; ring

/-- `λ_p / (p-1) → β⁴/24` as `p ↓ 1`. -/
theorem tendsto_near_one (β : ℝ) :
    Tendsto (fun q ↦ flatRate β q/(q-1)) (𝓝[>] 1) (𝓝 (β^4/24)) := by
  have hc : Continuous (fun q : ℝ ↦ β^4*(q*(q+1))/48) := by fun_prop
  have h := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi (1:ℝ)))
  have hv : β^4*((1:ℝ)*(1+1))/48 = β^4/24 := by ring
  rw [hv] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq' : q - 1 ≠ 0 := sub_ne_zero.2 (ne_of_gt hq)
  rw [flatRate_factor]
  field_simp

/-- The `p ≥ 2` upper bound shape `C p (β²(p-1))²` cannot hold on all of `(1,2)`. -/
theorem no_uniform_upper (β : ℝ) (hβ : β ≠ 0) :
    ¬ ∃ C : ℝ, ∀ q ∈ Ioo (1:ℝ) 2, flatRate β q ≤ C*q*(β^2*(q-1))^(2:ℝ) := by
  rintro ⟨C, hC⟩
  set ε : ℝ := 1/(48*(abs C)+2) with hε
  have hden : 0 < 48*(abs C)+2 := by positivity
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hεle : ε ≤ 1/2 := by
    rw [hε]; apply div_le_div_of_nonneg_left zero_le_one two_pos; linarith [abs_nonneg C]
  have hq : (1+ε) ∈ Ioo (1:ℝ) 2 := ⟨by linarith, by linarith⟩
  have h := hC (1+ε) hq
  rw [Real.rpow_two] at h
  have hb : 0 < β^4 := by positivity
  have hm : 0 < β^4*(1+ε)*ε := by positivity
  have e1 : flatRate β (1+ε) = (β^4*(1+ε)*ε) * ((2+ε)/48) := by unfold flatRate; ring
  have e2 : C*(1+ε)*(β^2*((1+ε)-1))^2 = (β^4*(1+ε)*ε) * (C*ε) := by ring
  rw [e1, e2] at h
  have h2 : (2+ε)/48 ≤ C*ε := le_of_mul_le_mul_left h hm
  have h3 : C*ε ≤ (abs C)*ε := mul_le_mul_of_nonneg_right (le_abs_self C) hεpos.le
  have h4 : (abs C)*ε < 1/48 := by
    rw [hε, mul_one_div, div_lt_div_iff₀ hden (by norm_num)]
    linarith [abs_nonneg C]
  linarith

/-- On `(1,2)` the cited rate is squeezed between two multiples of `p - 1`; the upper one
is the interpolation bound `(p-1) λ_2`. -/
theorem interpolation_order (β q : ℝ) (hq : q ∈ Ioo (1:ℝ) 2) :
    β^4/24*(q-1) ≤ flatRate β q ∧ flatRate β q ≤ (q-1)*flatRate β 2 := by
  obtain ⟨h1, h2⟩ := hq
  have hb : 0 ≤ β^4 := by positivity
  have hq1 : 0 ≤ q - 1 := by linarith
  have hlo : 2 ≤ q*(q+1) := by nlinarith
  have hhi : q*(q+1) ≤ 6 := by nlinarith
  have hbq : 0 ≤ β^4*(q-1) := mul_nonneg hb hq1
  rw [flatRate_factor, flatRate_two]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hlo hbq]
  · nlinarith [mul_le_mul_of_nonneg_left hhi hbq]

open EuclideanGaussianHeat EuclideanGaussianSource

local notation "X" => Space 1
local notation "μ" => (volume : Measure X)
local notation "p" => sourceKernel 1
local notation "k" => properties 1

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [Q.IsComplete]
  (β : ℝ) (D : IsonormalData.Data (Lp ℝ 2 μ) Ω Q) {ι : Type*}
  (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

/-- **Cited input** (Ghosal–Lin 2023, Theorem 1.1, rescaled to the generator `Δ` as in the
paper): for every original white mild solution on `ℝ` with flat data, every point and every
real `q > 1`, the order-`q` Lyapunov exponent is `flatRate β q`. -/
def Hypothesis : Prop :=
  ∀ (u : WhiteMildCompetitor.Solution μ p (k).measurable D basis (fun _ ↦ 1) β) (x : X) (q : ℝ),
    1 < q → Tendsto (fun t : ℝ ↦ Real.log (∫ ω, u.value ((t.toNNReal,x),ω)^q ∂Q)/t)
      atTop (𝓝 (flatRate β q))

/-- The cited normalization agrees with the order-two rate proved in Lean. -/
theorem hypothesis_consistent_two (H : Hypothesis β D basis)
    (u : WhiteMildCompetitor.Solution μ p (k).measurable D basis (fun _ ↦ 1) β) (x : X) :
    flatRate β 2 = β^4/8 := by
  have h1 := H u x 2 one_lt_two
  simp only [Real.rpow_two] at h1
  exact tendsto_nhds_unique h1 (EuclideanWhiteFlatRateTwo.rate β D basis u x)

end BCCK.CitedGhosalLin
