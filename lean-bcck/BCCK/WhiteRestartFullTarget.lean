module
public import BCCK.RestartSeriesSummability
public import BCCK.FundamentalWhiteRestartSamples
public import BCCK.OriginalRestartCutoff
public import BCCK.WhiteHeatMildIdentity

/-! The same original white endpoint chaos has a genuinely summed predictable target. -/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal NNReal Topology
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteRestartFullTarget
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hr : 0 ≤ r) (hr1 : r < 1)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))


local notation "J" => FundamentalWhitePast.chronological μ p heat β r dw c C hc hC hr hr1 hu D basis
local notation "I" => FundamentalWhiteNorm.term μ p heat β r dw c C hc hC hr hr1 hu D basis


local notation "Time" => PAM.HilbertStepEnergy.timeMeasure
local notation "J₀" => FundamentalWhiteRestartPrior.kernels μ p heat β r dw c C hc hC hr hr1 hu D basis
local notation "I₀" => GivenChronologicalCreation.integral D basis
local notation "V" => FundamentalWhiteSum.value μ p heat β r dw c C hc hC hr hr1 hu D basis
local notation "Γ" => fun T hT x y n ↦ GivenChronologicalCreation.lift D basis n (J n T hT x y)
local notation "Past" => OriginalRestartCutoff.past D

local instance predictable_fact : Fact (D.filtration.predictable ≤
    (inferInstance : MeasurableSpace (ℝ≥0 × Ω))) :=
  ⟨PAM.PredictableHilbertLp.predictable_le D.filtration⟩

theorem integral_order (T : ℝ≥0) (hT : 0 < (T:ℝ)) (x y : X) (n : ℕ) :
    I₀ (Γ (T:ℝ) hT x y n) = I (n+1) (T:ℝ) hT x y :=
  (GivenChronologicalCreation.integral_lift D basis n _).trans
    (FundamentalWhiteRestartPrior.kernels_integral μ p heat β r dw c C hc hC hr hr1 hu D basis T hT x y (n+1))

include hdw hl in
private theorem summable_endpoint_norm (T : ℝ) (hT : 0 < T) (x y : X) :
    Summable (fun n ↦ ‖I n T hT x y‖) := by
  obtain ⟨_,_,_,_,h⟩ := FundamentalWhiteSeries.summable_norm μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis 2 one_le_two
  simpa only [ENNReal.ofReal_ofNat,Lp.norm_def,lpNorm] using (h T hT x y).2.1

omit [MetricSpace X] [SigmaFinite μ] in
private theorem target_complete : CompleteSpace (GivenChronologicalCreation.Target D) := inferInstance

include hdw hl in
theorem exists_total (T : ℝ≥0) (hT : 0 < (T:ℝ)) (x y : X) :
    ∃ u, HasSum (Γ (T:ℝ) hT x y) u := by
  let : CompleteSpace (GivenChronologicalCreation.Target D) := target_complete μ D
  exact RestartSeriesSummability.exists_hasSum_preimage (I₀) (Γ (T:ℝ) hT x y)
    (fun n ↦ I n (T:ℝ) hT x y)
    (integral_order μ p heat β r dw c C hc hC hr hr1 hu D basis T hT x y)
    (summable_endpoint_norm μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis T hT x y)

include hdw hl in
theorem integral_total (T : ℝ≥0) (hT : 0 < (T:ℝ)) (x y : X)
    (u : GivenChronologicalCreation.Target D) (hU : HasSum (Γ (T:ℝ) hT x y) u) :
    I₀ u = V (T:ℝ) hT x y - I 0 (T:ℝ) hT x y := by
  have h := (I₀).toContinuousLinearMap.hasSum hU
  have hv := (hasSum_nat_add_iff' 1).mpr
    (FundamentalWhiteSum.hasSum_value μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis T hT x y)
  simp only [Finset.sum_range_one] at hv
  exact (h.congr_fun (fun n ↦ (integral_order μ p heat β r dw c C hc hC hr hr1 hu D basis T hT x y n).symm)).unique hv

theorem support_order (T : ℝ≥0) (hT : 0 < (T:ℝ)) (x y : X) (n : ℕ) :
    (Ioc (0 : ℝ≥0) T ×ˢ (univ : Set Ω)).indicator
      (GivenChronologicalCreation.lift D basis n (J n (T:ℝ) hT x y)).val
    =ᵐ[(Time).prod P] (GivenChronologicalCreation.lift D basis n (J n (T:ℝ) hT x y)).val := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let q := J n (T:ℝ) hT x y
  let u := GivenChronologicalCreation.lift D basis n q
  apply WhitePredictableSupport.supported_of_sections P
    (GivenChronologicalRows.coefficient D basis n).toContinuousLinearMap
    (fun s ↦ GivenChronologicalRows.row D basis n q s) u.val T
    ((GivenRandomizeSections.lift_sections D basis n q).mono (fun _ h ↦ h.symm))
  have h := FundamentalWhitePast.row_zero_outside μ p heat β r dw c C hc hC hr hr1 hu D basis n T hT x y
  filter_upwards [h] with s hs hp
  apply hs
  intro hsi
  exact hp ⟨hsi.1, NNReal.coe_le_coe.mp hsi.2.le⟩


theorem support_total (T : ℝ≥0) (hT : 0 < (T:ℝ)) (x y : X)
    (u : GivenChronologicalCreation.Target D) (hU : HasSum (Γ (T:ℝ) hT x y) u) :
    (Ioc (0 : ℝ≥0) T ×ˢ (univ : Set Ω)).indicator u.val
      =ᵐ[(Time).prod P] u.val := by
  have h (n : ℕ) : Past T (Γ (T:ℝ) hT x y n) = Γ (T:ℝ) hT x y n :=
    Subtype.ext (Lp.ext ((OriginalRestartCutoff.past_ae D T _).trans
      (support_order μ p heat β r dw c C hc hC hr hr1 hu D basis T hT x y n)))
  have hp := (Past T).hasSum hU
  have he := (hp.congr_fun (fun n ↦ (h n).symm)).unique hU
  have hpast := OriginalRestartCutoff.past_ae D T u
  rw [he] at hpast
  exact hpast.symm

end BCCK.WhiteRestartFullTarget
