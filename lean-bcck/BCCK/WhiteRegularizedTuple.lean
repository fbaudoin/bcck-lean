module

public import BCCK.WhiteRegularizedWick
public import BCCK.WhiteWickTupleAverage

/-! # Literal path expectations of the actual white regularized chaos coefficients -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.WhiteRegularizedTuple

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (ν : Measure A) [IsProbabilityMeasure ν]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (r C : ℝ) (hC : 0 ≤ C) (hu : ∀ s > 0, ∀ x, p s x x ≤ C * s ^ (-r))
  (T : ℝ≥0) (hT : 0 < (T : ℝ)) (ε : ℝ) (hε : 0 < ε) (x : X)
  (hlaw : ∀ A : Set X, MeasurableSet A →
    ν.real (B T ⁻¹' A) = ∫ y in A, p T x y ∂μ)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)

local notation "f" => u₀ ∘ B T
local notation "v" => WhiteSmoothedPath.direction μ p k.measurable k.symmetric k.chapman
  B hB r C hC hu (T : ℝ) ε hT hε
local notation "R" => ‖β‖ * Real.sqrt ((T : ℝ) * (C * 2 ^ (-r) * ε ^ (-r)))
local notation "F" => WhiteSmoothedPath.raw p B T ε
local notation "K" => WhiteRegularizedWick.kernel μ p k ν B hB r C hC hu T hT ε hε u₀ β

include hlaw h₀ hb in
theorem kernel_ae [IsSeparable (TemporalNoise.timeMeasure.prod μ)] (n : ℕ) :
    WhiteHeatTensor.equivalence μ n (K n).val =ᵐ[WhiteHeatChainMeasure.tuple μ n]
      (fun w ↦ ∫ a, (f a * (n.factorial : ℝ)⁻¹) * ∏ i, β * F (a,w i) ∂ν) := by
  have hf : Measurable f := h₀.comp (hB.comp (measurable_const.prodMk measurable_id))
  have hm := (WhiteSmoothedPath.measurable_raw p k.measurable B hB T ε).const_mul β
  have hrep (a : A) : WhiteProductNoise.equivalence μ ((β • v) a) =ᵐ[WhiteHeatChainMeasure.base μ]
      fun q ↦ β * F (a,q) := by
    rw [Pi.smul_apply, map_smul]
    filter_upwards [Lp.coeFn_smul β (WhiteProductNoise.equivalence μ (v a)),
      WhiteSmoothedPath.direction_ae μ p k.measurable k.symmetric k.chapman
        B hB r C hC hu T ε hT hε a] with q hq hq'
    rw [hq, Pi.smul_apply, smul_eq_mul, hq']
  exact WhiteWickTupleAverage.kernel_ae μ ν (β • v) f (fun q ↦ β * F q)
    (WhiteRegularizedWick.stronglyMeasurable_scaled_direction μ p k B hB r C hC hu T hT ε hε β)
      R (WhiteRegularizedWick.norm_scaled_direction μ p k B hB r C hC hu T hT ε hε β)
      hf (WhiteRegularizedWick.memLp_initial μ p k ν B hB T hT x hlaw u₀ h₀ hb) hm hrep n

end BCCK.WhiteRegularizedTuple
