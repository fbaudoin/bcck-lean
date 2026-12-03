module

public import BCCK.RieszWickHeatIdentification
public import BCCK.ColoredSourceChaosSum
public import BCCK.WienerSmoothingLimit

/-! # Nonnegativity of the original colored heat-chaos sum by the actual Wick limit -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.RieszWickNonneg

variable {X A Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mA : MeasurableSpace A] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (r C : ℝ) (hC : 0 ≤ C) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2 * γ < r) (hD : 0 < 1 + 2 * γ - r)
  (P : X → Measure A) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ E : Set X, MeasurableSet E →
    (P x).real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (ℱ : Filtration ℝ≥0 mA) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (h₀n : 0 ≤ᵐ[μ] u₀)
  (β : ℝ) (hβ : 0 ≤ β) (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X)
  (hstart : ∀ᵐ a ∂P x, B 0 a = x)
  {ν : Measure Ω} [ν.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω ν)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable)))

local notation "dt" => TemporalNoise.timeMeasure
local notation "hcont" => RieszWickChainComparison.continuous_positive p hp
local notation "Tpos" => NNReal.coe_pos.mp hT
local notation "K" => ColoredSourceChaosSum.kernels μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β T hT x
local notation "U" => ColoredSourceChaosSum.value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis T hT x
local notation "S" => RieszHeatSmoothing.symmetric μ γ p k r C hu
local notation "V" => WienerSmoothingLimit.value D basis S K
local notation "W" => fun (ε : ℝ≥0) (hε : 0 < ε) ↦
  RieszRegularizedWick.value μ p k hcont (P x) B hB r C hC hu γ hγ hγr T ε
    (NNReal.coe_pos.mpr hε) u₀ β D

set_option maxHeartbeats 750000 in
include hlaw hadapt hsmp h₀n hβ hstart in
theorem regularized_eq (ε : ℝ≥0) (hε : 0 < ε) : W ε hε = V ε := by
  let : IsSeparable ((dt).prod μ) := inferInstance
  have hG := RieszRegularizedWick.hasSum_value μ p k hcont (P x) B hB r C hC hu γ hγ hγr
    T hT ε (NNReal.coe_pos.mpr hε) x (hlaw T Tpos x) u₀ h₀ hb β D basis
  have hK := WienerSmoothingLimit.hasSum_value D basis S K
    (RieszHeatSmoothing.norm_symmetric_le μ γ p k r C hu)
    (ColoredSourceChaosSum.summable_norm μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis T hT x) ε
  have he (n : ℕ) : RieszRegularizedWick.kernel μ p k hcont (P x) B hB r C hC hu γ hγ hγr
      T ε (NNReal.coe_pos.mpr hε) u₀ β n = S ε n (K n) := by
    cases n with
    | zero =>
      exact RieszWickHeatIdentification.zero_order μ p k hp r C hC hu γ hγ hγr
        P B hB hlaw u₀ h₀ hb β T hT x ε hε
    | succ n =>
      exact RieszWickHeatIdentification.positive_order μ p k hp r C hC hu γ hγ hγr hD
        P B hB hlaw ℱ hadapt hsmp u₀ h₀ hb h₀n β hβ T hT x ε hε hstart n
  exact hG.unique (by simpa only [← he] using hK)

include s hp hB hlaw hadapt hsmp h₀n hβ hstart in
theorem chaos_ae_nonneg : 0 ≤ᵐ[ν] U := by
  have hfix (n : ℕ) : S 0 n (K n) = K n := congrArg (fun L ↦ L (K n))
    (RieszHeatSmoothing.symmetric_zero μ γ p k r C hu n)
  rw [← show V 0 = U from WienerSmoothingLimit.value_eq D basis S K 0 hfix]
  apply WienerSmoothingLimit.ae_nonneg_at_closure D basis S K
    (RieszHeatSmoothing.norm_symmetric_le μ γ p k r C hu)
    (RieszHeatSmoothing.continuous_symmetric μ γ p k s r C hu)
    (ColoredSourceChaosSum.summable_norm μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis T hT x)
    (Ioi 0) 0 (by rw [closure_Ioi]; exact le_rfl)
  intro ε hε
  rw [← regularized_eq μ p k hp r C hC hu γ hγ hγr hD P B hB hlaw ℱ hadapt hsmp
    u₀ h₀ hb h₀n β hβ T hT x hstart D basis ε hε]
  let : IsSeparable ((dt).prod μ) := inferInstance
  exact RieszRegularizedWick.value_ae_nonneg μ p k hcont (P x) B hB r C hC hu γ hγ hγr
    T hT ε (NNReal.coe_pos.mpr hε) x (hlaw T Tpos x) u₀ h₀ hb β D h₀n

end BCCK.RieszWickNonneg
