module

public import PAM.L2Pairing

/-!
# Expectation and terminal pairing of supplied L² limits

This module transports identities already proved for elementary integrals
through an actual L² limit. It does not construct approximations, prove their
convergence, or identify a mild solution. The filters in uniqueness arguments
are explicitly nontrivial. Unconditional sums use all finite subsets.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace PAM.L2StochasticLimit

noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Pairing with a fixed L² variable is continuous for actual L² representatives. -/
theorem continuous_pairing (Z : Lp ℝ 2 μ) :
    Continuous (fun X : Lp ℝ 2 μ ↦ ∫ ω, X ω * Z ω ∂μ) := by
  exact (continuous_id.inner continuous_const).congr
    (fun X ↦ L2Pairing.inner_eq_integral_mul X Z)

/-- A supplied L² limit preserves terminal pairing and its supplied scalar limit.
The nontrivial filter prevents a vacuous uniqueness conclusion. -/
theorem pairing_eq_of_tendsto {l : Filter ι} [l.NeBot]
    (X : ι → Lp ℝ 2 μ) (S Z : Lp ℝ 2 μ) (a : ι → ℝ) (c : ℝ)
    (hX : Tendsto X l (𝓝 S))
    (ha : ∀ᶠ i in l, (∫ ω, X i ω * Z ω ∂μ) = a i)
    (hc : Tendsto a l (𝓝 c)) :
    (∫ ω, S ω * Z ω ∂μ) = c := by
  have hp := (continuous_pairing Z).continuousAt.tendsto.comp hX
  exact tendsto_nhds_unique hp (hc.congr' (Filter.Eventually.mono ha fun _ hi ↦ hi.symm))

/-- A genuinely deterministic L² offset pairs to zero with a centered L²
variable. Determinism and centering are explicit, independently checkable inputs. -/
theorem integral_mul_eq_zero_of_ae_const (D Z : Lp ℝ 2 μ) (d : ℝ)
    (hD : (D : Ω → ℝ) =ᵐ[μ] (fun _ ↦ d)) (hZ : (∫ ω, Z ω ∂μ) = 0) :
    (∫ ω, D ω * Z ω ∂μ) = 0 := by
  calc
    (∫ ω, D ω * Z ω ∂μ) = ∫ ω, d * Z ω ∂μ := by
      apply integral_congr_ae
      filter_upwards [hD] with ω hω
      rw [hω]
    _ = 0 := by rw [integral_const_mul, hZ, mul_zero]

variable [IsFiniteMeasure μ]

/-- On a finite measure space expectation is a continuous real L² functional.
The proof uses the actual L² constant one and a.e. equality of representatives. -/
theorem continuous_integral :
    Continuous (fun X : Lp ℝ 2 μ ↦ ∫ ω, X ω ∂μ) := by
  let one : Lp ℝ 2 μ := MemLp.toLp (fun _ : Ω ↦ (1 : ℝ)) (memLp_const 1)
  have hone : (one : Ω → ℝ) =ᵐ[μ] (fun _ ↦ (1 : ℝ)) := MemLp.coeFn_toLp (memLp_const 1)
  have heq : (fun X : Lp ℝ 2 μ ↦ ∫ ω, X ω ∂μ) =
      (fun X : Lp ℝ 2 μ ↦ ∫ ω, X ω * one ω ∂μ) := by
    funext X
    apply integral_congr_ae
    filter_upwards [hone] with ω hω
    simp only [hω, mul_one]
  rw [heq]
  exact continuous_pairing one

/-- Actual L² convergence implies convergence of the expectations. -/
theorem tendsto_integral {l : Filter ι} (X : ι → Lp ℝ 2 μ) (S : Lp ℝ 2 μ)
    (hX : Tendsto X l (𝓝 S)) :
    Tendsto (fun i ↦ ∫ ω, X i ω ∂μ) l (𝓝 (∫ ω, S ω ∂μ)) :=
  continuous_integral.continuousAt.tendsto.comp hX

/-- Centering passes through a supplied L² limit without a uniform-integrability
assumption. This proves no assertion that such an approximation exists. -/
theorem integral_eq_zero_of_tendsto {l : Filter ι} [l.NeBot]
    (X : ι → Lp ℝ 2 μ) (S : Lp ℝ 2 μ) (hX : Tendsto X l (𝓝 S))
    (hzero : ∀ᶠ i in l, (∫ ω, X i ω ∂μ) = 0) :
    (∫ ω, S ω ∂μ) = 0 := by
  exact tendsto_nhds_unique (tendsto_integral X S hX)
    (tendsto_const_nhds.congr' (Filter.Eventually.mono hzero fun _ hi ↦ hi.symm))

/-- A supplied unconditional L² sum transports expectation to the actual scalar
sum over all finite subsets. -/
theorem hasSum_integral (X : ι → Lp ℝ 2 μ) (S : Lp ℝ 2 μ)
    (hX : HasSum X S) :
    HasSum (fun i ↦ ∫ ω, X i ω ∂μ) (∫ ω, S ω ∂μ) := by
  let one : Lp ℝ 2 μ := MemLp.toLp (fun _ : Ω ↦ (1 : ℝ)) (memLp_const 1)
  have hone : (one : Ω → ℝ) =ᵐ[μ] (fun _ ↦ (1 : ℝ)) := MemLp.coeFn_toLp (memLp_const 1)
  have heq (Y : Lp ℝ 2 μ) : (∫ ω, Y ω * one ω ∂μ) = ∫ ω, Y ω ∂μ := by
    apply integral_congr_ae
    filter_upwards [hone] with ω hω
    simp only [hω, mul_one]
  simpa only [heq] using L2Pairing.hasSum_integral_mul X S one hX

/-- Centered summands have a centered unconditional L² sum. -/
theorem integral_eq_zero_of_hasSum (X : ι → Lp ℝ 2 μ) (S : Lp ℝ 2 μ)
    (hX : HasSum X S) (hzero : ∀ i, (∫ ω, X i ω ∂μ) = 0) :
    (∫ ω, S ω ∂μ) = 0 := by
  have hz : HasSum (fun _ : ι ↦ (0 : ℝ)) (∫ ω, S ω ∂μ) := by
    simpa only [hzero] using hasSum_integral X S hX
  exact hz.unique hasSum_zero

end

end PAM.L2StochasticLimit
