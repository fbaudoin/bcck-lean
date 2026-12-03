module

public import BCCK.WhiteWickHeatIdentification
public import BCCK.WhiteMildWellposedness

/-! # Fixed-positive-time nonnegativity of the original white mild solution -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace BCCK.WhiteWickNonneg

variable {X A Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mA : MeasurableSpace A] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (P : X → Measure A) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ E : Set X, MeasurableSet E →
    (P x).real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (ℱ : Filtration ℝ≥0 mA) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hr : r < 1) (hC : 0 ≤ C) (β : ℝ)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (h₀n : 0 ≤ᵐ[μ] u₀)
  {ν : Measure Ω} [ν.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω ν)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
  (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) (hstart : ∀ᵐ ω ∂P x, B 0 ω = x)

local notation "Tpos" => NNReal.coe_pos.mp hT
local notation "LT" => hlaw T Tpos x
local notation "d" => fun t ht x ↦ hu t ht x x
local notation "K" => WhiteSourceChaosSum.kernels μ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C d hr hC β u₀ h₀ hb (T : ℝ) hT x
local notation "U" => WhiteSourceChaosSum.value μ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C d hr hC β u₀ h₀ hb D basis (T : ℝ) hT x
local notation "S" => WhiteHeatSmoothing.symmetric μ p s
local notation "V" => WhiteHeatChaosSmoothing.value μ p k s r C hu hr hC β u₀ h₀ hb D basis (T : ℝ) hT x
local notation "εpos" => NNReal.coe_pos.mpr
local notation "L" => fun (ε : ℝ≥0) (hε : 0 < ε) ↦ WhiteRegularizedWick.value μ p k (P x) B hB r C hC d
  T hT ε (εpos hε) u₀ D β

include hp hlaw hadapt hsmp h₀n hstart in
theorem regularized_eq (ε : ℝ≥0) (hε : 0 < ε) : L ε hε = V ε := by
  let : IsSeparable (TemporalNoise.timeMeasure.prod μ) := inferInstance
  have hG := WhiteRegularizedWick.hasSum_value μ p k (P x) B hB r C hC d T hT ε
    (εpos hε) x LT u₀ h₀ hb D β basis
  have hK := WienerSmoothingLimit.hasSum_value D basis S K
    (WhiteHeatSmoothing.norm_symmetric_le μ p k s r C hu)
    (WhiteHeatChaosSmoothing.summable_norm_source μ p k r C hu hr hC β u₀ h₀ hb D basis T hT x) ε
  have he (n : ℕ) : WhiteRegularizedWick.kernel μ p k (P x) B hB r C hC d T hT ε (εpos hε) u₀ β n =
      S ε n (K n) := by
    cases n with
    | zero =>
      exact WhiteWickHeatIdentification.zero_order μ p k s P B hB hlaw
        r C hu hr hC β u₀ h₀ hb T hT x ε hε
    | succ n =>
      exact WhiteWickHeatIdentification.positive_order μ p k s P B hB hp hlaw
        ℱ hadapt hsmp r C hu hr hC β u₀ h₀ hb h₀n T hT x hstart ε hε n
  change L ε hε = WienerSmoothingLimit.value D basis S K ε
  exact hG.unique (by simpa only [← he] using hK)

include s hB hp hlaw hadapt hsmp h₀n hstart in
theorem chaos_ae_nonneg : 0 ≤ᵐ[ν] U := by
  rw [← WhiteHeatChaosSmoothing.value_zero μ p k s r C hu hr hC β u₀ h₀ hb D basis T hT x]
  apply WienerSmoothingLimit.ae_nonneg_at_closure D basis S K
    (WhiteHeatSmoothing.norm_symmetric_le μ p k s r C hu)
    (WhiteHeatSmoothing.continuous_symmetric μ p k s r C hu)
    (WhiteHeatChaosSmoothing.summable_norm_source μ p k r C hu hr hC β u₀ h₀ hb D basis T hT x)
    (Ioi 0) 0 (by rw [closure_Ioi]; exact le_rfl)
  intro ε hε
  change 0 ≤ᵐ[ν] V ε
  rw [← regularized_eq μ p k s P B hB hp hlaw ℱ hadapt hsmp r C hu hr hC β
    u₀ h₀ hb h₀n D basis T hT x hstart ε hε]
  let : IsSeparable (TemporalNoise.timeMeasure.prod μ) := inferInstance
  exact WhiteRegularizedWick.value_ae_nonneg μ p k (P x) B hB r C hC d T hT ε
    (εpos hε) x LT u₀ h₀ hb D β h₀n

include s hB hp hlaw hadapt hsmp r C hu hr hC h₀ hb h₀n hT hstart in
theorem solution_ae_nonneg
    (v : WhiteMildCompetitor.Solution μ p k.measurable D basis u₀ β) :
    0 ≤ᵐ[ν] fun ω ↦ v.value ((T,x),ω) := by
  let v' := WhiteMildWellposedness.constructed μ p k.measurable k.nonneg k.mass k.symmetric
    k.chapman r C d hr hC β u₀ h₀ hb D basis
  have hv := WhiteMildChaosCoefficients.unique μ p k.measurable k.nonneg k.mass k.symmetric
    k.chapman r C d hr hC β u₀ h₀ hb D basis v v' T x
  have hfield : (fun ω ↦ v'.value ((T,x),ω)) =ᵐ[ν] U :=
    WhiteChaosJointField.field_ae μ p k.measurable k.nonneg k.mass k.symmetric
      k.chapman r C d hr hC β u₀ h₀ hb D basis T hT x
  filter_upwards [hv.trans hfield, chaos_ae_nonneg μ p k s P B hB hp hlaw ℱ hadapt hsmp
    r C hu hr hC β u₀ h₀ hb h₀n D basis T hT x hstart] with ω he hn
  exact he.symm ▸ hn

end BCCK.WhiteWickNonneg
