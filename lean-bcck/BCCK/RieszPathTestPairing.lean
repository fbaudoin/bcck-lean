module
public import BCCK.RieszTestHeatPairing
public import BCCK.RieszSmoothedPath
public import BCCK.ElementaryTemporalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Original positive-order Gaussian test pairing along each smoothed diffusion path -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.RieszPathTestPairing

variable {X A : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace A] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (hp : Continuous (fun q : {t : ℝ // 0 < t} × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (r C : ℝ) (hC : 0 ≤ C) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2*γ < r)
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (T : ℝ≥0) (hT : 0 < (T:ℝ)) (ε : ℝ) (hε : 0 < ε)
  (ψ : RieszSobolev.TestSpace μ γ p k.measurable)

local notation "Emb" => RieszSobolev.embed μ γ p k.measurable
local notation "H" => ElementaryTemporalIntegral.interval 0 T (Emb ψ)
local notation "D" => RieszSmoothedPath.direction μ p k hp r C hC hu γ hγ hγr B hB (T:ℝ) ε hε
local notation "V" => AdmissiblePotential.potential μ (RieszKernel.kernel (2*γ) p) (ψ : X → ℝ)

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- The positive-order test retains the exact original time and spatial norm. -/
theorem norm_test_sq :
    ‖H‖^2 = (T:ℝ)*‖Emb ψ‖^2 := by
  rw [← real_inner_self_eq_norm_sq, ElementaryTemporalIntegral.inner_interval 0 T zero_le,
    NNReal.coe_zero, sub_zero, real_inner_self_eq_norm_sq]

/-- The original singular-covariance test pairs with a regularized path through
ordinary heat evolution of its actual source G_(2γ) signed potential. -/
theorem inner_path (a : A) :
    inner ℝ H (D a) =
      ∫ s in Ioo (0:ℝ) T, HeatInitialProfile.value μ p V ε (B s.toNNReal a) := by
  rw [TemporalNoise.inner_eq_timeIntegral]
  have hleft := ElementaryTemporalIntegral.interval_ae 0 T (Emb ψ)
  have hright := (RieszSmoothedPath.memLp_raw μ p k hp r C hC hu γ hγ hγr B hB
    (T:ℝ) ε hε a).coeFn_toLp
  have hEq : (fun t ↦ inner ℝ (H t) (D a t)) =ᵐ[TemporalNoise.timeMeasure]
      (Ioo (0:ℝ) T).indicator
        (fun t ↦ HeatInitialProfile.value μ p V ε (B ((T:ℝ)-t).toNNReal a)) := by
    filter_upwards [hleft,hright] with t hL hR
    change (D a) t = RieszSmoothedPath.directionRaw μ p k r C hu γ hγ hγr B
      (T:ℝ) ε hε (a,t) at hR
    change H t = (Ioc (0:ℝ) T).indicator (fun _ ↦ Emb ψ) t at hL
    rw [hL,hR]
    by_cases ht : t ∈ Ioo (0:ℝ) T
    · rw [indicator_of_mem (Ioo_subset_Ioc_self ht),indicator_of_mem ht,
        RieszSmoothedPath.directionRaw,indicator_of_mem ht]
      exact RieszTestHeatPairing.inner_row μ p k r C hu γ hγ hγr ψ ε hε (B ((T:ℝ)-t).toNNReal a)
    · simp only [indicator_of_notMem ht,RieszSmoothedPath.directionRaw,inner_zero_right]
  change (∫ t, inner ℝ (H t) (D a t) ∂TemporalNoise.timeMeasure) = _
  rw [integral_congr_ae hEq,integral_indicator measurableSet_Ioo,TemporalNoise.timeMeasure,
    Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (show Ioo (0:ℝ) T ⊆ Ioi 0 from fun _ hs ↦ hs.1)]
  let g (t : ℝ) := HeatInitialProfile.value μ p V ε (B t.toNNReal a)
  change (∫ s in Ioo (0:ℝ) T, g (T-s)) = ∫ s in Ioo (0:ℝ) T, g s
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le T.coe_nonneg, ← intervalIntegral.integral_of_le T.coe_nonneg]
  simpa only [sub_self,sub_zero] using intervalIntegral.integral_comp_sub_left g (T:ℝ)
    (a := 0) (b := (T:ℝ))
end BCCK.RieszPathTestPairing
