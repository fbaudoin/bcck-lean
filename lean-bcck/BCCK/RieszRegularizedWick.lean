module

public import BCCK.RieszSmoothedPath
public import BCCK.IsometricWickTupleAverage
public import BCCK.WhiteRegularizedWick

/-! # The actual colored Wick path average and its finite physical coefficients -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.RieszRegularizedWick

variable {X A Ω : Type*} [MeasurableSpace X] [TopologicalSpace X] [FirstCountableTopology X]
  [SecondCountableTopology X] [BorelSpace X] [MeasurableSpace A] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (hp : Continuous (fun q : {t : ℝ // 0 < t} × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (ν : Measure A) [IsProbabilityMeasure ν]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (r C : ℝ) (hC : 0 ≤ C) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2 * γ < r)
  (T : ℝ≥0) (hT : 0 < (T : ℝ)) (ε : ℝ) (hε : 0 < ε) (x : X)
  (hlaw : ∀ E : Set X, MeasurableSet E →
    ν.real (B T ⁻¹' E) = ∫ y in E, p T x y ∂μ)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)
  {P : Measure Ω} (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω P)

local notation "H" => RieszSobolev.Sobolev μ γ p k.measurable
local notation "J" => RieszSobolev.realization μ γ p k.measurable
local notation "dt" => TemporalNoise.timeMeasure
local notation "f" => u₀ ∘ B T
local notation "v" => RieszSmoothedPath.direction μ p k hp r C hC hu γ hγ hγr B hB T ε hε
local notation "R" => ‖β‖ *
  Real.sqrt ((T : ℝ) * (C * Real.Gamma (r - 2 * γ) / Real.Gamma r * (2 * ε) ^ (2 * γ - r)))
local notation "g" => (fun q ↦ β * RieszSmoothedPath.shiftedRaw p γ B (T : ℝ) ε q)

def value : Lp ℝ 2 P := GivenWickAverage.average D ν (β • v) f

def kernel (n : ℕ) : HilbertWienerTransport.Kernel H n :=
  GivenWickKernelAverage.kernel ν (β • v) f n

include hT in
theorem norm_scaled_direction (a : A) : ‖(β • v) a‖ ≤ R := by
  rw [Pi.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left
    (RieszSmoothedPath.norm_direction_le μ p k hp r C hC hu γ hγ hγr B hB T ε hT hε a)
    (norm_nonneg β)

theorem stronglyMeasurable_scaled_direction [IsSeparable ((dt).prod μ)] :
    StronglyMeasurable (β • v) :=
  (RieszSmoothedPath.stronglyMeasurable_direction μ p k hp r C hC hu γ hγ hγr
    B hB T ε hε).const_smul β

include hT hlaw h₀ hb in
theorem value_ae_nonneg [IsSeparable ((dt).prod μ)] (hn : 0 ≤ᵐ[μ] u₀) :
    0 ≤ᵐ[P] value μ p k hp ν B hB r C hC hu γ hγ hγr T ε hε u₀ β D := by
  have hsec : Measurable (B T) := hB.comp (measurable_const.prodMk measurable_id)
  have hn' := ae_of_ae_map hsec.aemeasurable
    ((WhiteRegularizedWick.law_ac μ p k ν B hB T hT x hlaw).ae_le hn)
  exact GivenWickAverage.average_ae_nonneg D ν (β • v) f
    (stronglyMeasurable_scaled_direction μ p k hp B hB r C hC hu γ hγ hγr T ε hε β)
    R (norm_scaled_direction μ p k hp B hB r C hC hu γ hγ hγr T hT ε hε β)
    (WhiteRegularizedWick.memLp_initial μ p k ν B hB T hT x hlaw u₀ h₀ hb) hn'

include hT hlaw h₀ hb in
theorem hasSum_value [P.IsComplete] [IsSeparable ((dt).prod μ)] {ι : Type*}
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space H)) :
    HasSum (fun n ↦ HilbertWienerTransport.integral D basis n
      (kernel μ p k hp ν B hB r C hC hu γ hγ hγr T ε hε u₀ β n))
      (value μ p k hp ν B hB r C hC hu γ hγ hγr T ε hε u₀ β D) :=
  GivenWickKernelAverage.hasSum_average D basis ν (β • v) f
    (stronglyMeasurable_scaled_direction μ p k hp B hB r C hC hu γ hγ hγr T ε hε β)
    R (norm_scaled_direction μ p k hp B hB r C hC hu γ hγ hγr T hT ε hε β)
    (WhiteRegularizedWick.memLp_initial μ p k ν B hB T hT x hlaw u₀ h₀ hb)

include hT hlaw h₀ hb in
theorem kernel_ae [IsSeparable ((dt).prod μ)] (n : ℕ) :
    IsometricChronologicalRows.physical μ J n
      (kernel μ p k hp ν B hB r C hC hu γ hγ hγr T ε hε u₀ β n).val
      =ᵐ[WhiteHeatChainMeasure.tuple μ n]
      fun w ↦ ∫ a, WhiteWickTupleAverage.raw f g n (a,w) ∂ν := by
  have hrep (a : A) : IsometricChronologicalRows.temporal μ J ((β • v) a)
      =ᵐ[WhiteHeatChainMeasure.base μ] fun q ↦ g (a,q) := by
    rw [Pi.smul_apply, map_smul]
    filter_upwards [Lp.coeFn_smul β (IsometricChronologicalRows.temporal μ J (v a)),
      RieszSmoothedPath.shifted_ae μ p k hp r C hC hu γ hγ hγr B hB T ε hε a]
      with q hq hq'
    change IsometricChronologicalRows.temporal μ J (v a) q =
      RieszSmoothedPath.shiftedRaw p γ B T ε (a,q) at hq'
    rw [hq, Pi.smul_apply, smul_eq_mul, hq']
  exact IsometricWickTupleAverage.kernel_ae μ J ν (β • v) f g
    (stronglyMeasurable_scaled_direction μ p k hp B hB r C hC hu γ hγ hγr T ε hε β)
    R (norm_scaled_direction μ p k hp B hB r C hC hu γ hγ hγr T hT ε hε β)
    (h₀.comp (hB.comp (measurable_const.prodMk measurable_id)))
    (WhiteRegularizedWick.memLp_initial μ p k ν B hB T hT x hlaw u₀ h₀ hb)
    ((RieszSmoothedPath.measurable_shiftedRaw μ p k γ B hB T ε).const_mul β) hrep n

end BCCK.RieszRegularizedWick
