module
public import BCCK.HeatInitialProfile
public import BCCK.HeatRows
public import BCCK.HeatTransitionExpectation
public import BCCK.SourceHeatKernelProperties

/-! # Original white test smoothing error at each positive diffusion time -/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.WhiteOccupationSectionError

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (Q : Measure A) [IsProbabilityMeasure Q]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (x : X) (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ E : Set X, MeasurableSet E →
    Q.real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (ψ : X → ℝ) (hψ : Measurable ψ) (hL : MemLp ψ 2 μ)

local notation "e" => fun (ε : ℝ≥0) (y : X) ↦ |HeatInitialProfile.value μ p ψ ε y-ψ y|
local notation "H" => hL.toLp ψ

include hB hlaw hψ in
/-- Each positive original diffusion time tests the heat approximation weakly in absolute value. -/
theorem average_le (t : ℝ≥0) (ht : 0 < t) (ε : ℝ≥0) (hε : 0 < ε) :
    (∫ a, e ε (B t a) ∂Q) ≤
      ‖HeatRows.row μ p heat.measurable heat.symmetric heat.chapman t ht x‖ * ‖s.operator ε H-H‖ := by
  let R := HeatRows.row μ p heat.measurable heat.symmetric heat.chapman t ht x
  let g := s.operator ε H-H
  have hm : Measurable (e ε) := by
    have hp : Measurable (fun y ↦ HeatInitialProfile.value μ p ψ ε y) :=
      (HeatInitialProfile.measurable_value μ p heat.measurable ψ hψ).comp
        (measurable_const.prodMk measurable_id)
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using (hp.sub hψ).norm
  have hb : Measurable (B t) := hB.comp (measurable_const.prodMk measurable_id)
  have hk : Measurable (Function.uncurry (p t)) := heat.measurable.comp
    (measurable_const.prodMk measurable_id)
  rw [HeatTransitionExpectation.expectation μ Q (B t) hb (p t) hk (heat.nonneg t ht)
    x (hlaw t ht) (e ε) hm]
  let v := (Lp.memLp g).norm.toLp (fun y ↦ ‖g y‖)
  have hv : ‖v‖ = ‖g‖ := by
    rw [Lp.norm_toLp,Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
      ((Lp.memLp g).norm.aestronglyMeasurable) (Lp.aestronglyMeasurable g)
      (ae_of_all μ (fun _ ↦ norm_norm _)))
  have hRep : (fun y ↦ v y) =ᵐ[μ] e ε := by
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp g).norm), Lp.coeFn_sub (s.operator ε H) H,
      s.kernel ε hε H, MemLp.coeFn_toLp hL] with y h₁ h₂ h₃ h₄
    change v y = ‖g y‖ at h₁
    change g y = s.operator ε H y-H y at h₂
    have hi : (∫ z, p (ε:ℝ) y z*H z ∂μ) = ∫ z, p (ε:ℝ) y z*ψ z ∂μ :=
      integral_congr_ae ((MemLp.coeFn_toLp hL).mono (fun z hz ↦ congrArg (p (ε:ℝ) y z * ·) hz))
    rw [h₁,h₂,h₃,h₄,hi,Real.norm_eq_abs,HeatInitialProfile.value,ite_eq_left (NNReal.coe_pos.mpr hε),
      HeatSpatialSmoothing.average]
  have hh : (∫ y, p (t:ℝ) x y * e ε y ∂μ) = inner ℝ R v := by
    rw [PAM.L2Pairing.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [HeatRows.row_ae μ p heat.measurable heat.symmetric heat.chapman t ht x,hRep]
      with y h₁ h₂
    change R y = _ at h₁
    rw [h₁,h₂]
  rw [hh,← hv]
  exact (le_abs_self _).trans (abs_real_inner_le_norm R v)

include hB hlaw hψ heat s hL in
/-- On each positive original diffusion marginal, heat approximation converges in L¹. -/
theorem tendsto_average (t : ℝ≥0) (ht : 0 < t) :
    Tendsto (fun ε : ℝ≥0 ↦ ∫ a, e ε (B t a) ∂Q) (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto (fun ε : ℝ≥0 ↦ ‖s.operator ε H-H‖) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ≥0 ↦ ‖s.operator ε H-H‖) :=
      ((s.continuous H).sub continuous_const).norm
    have ht : Tendsto (fun ε : ℝ≥0 ↦ ‖s.operator ε H-H‖) (𝓝[>] 0)
        (𝓝 ‖s.operator 0 H-H‖) := (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [s.zero,ContinuousLinearMap.id_apply,sub_self,norm_zero] using ht
  have hr := hs.const_mul ‖HeatRows.row μ p heat.measurable heat.symmetric heat.chapman t ht x‖
  simp only [mul_zero] at hr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
  · exact Eventually.of_forall (fun _ ↦ integral_nonneg (fun _ ↦ abs_nonneg _))
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact average_le μ p heat s Q B hB x hlaw ψ hψ hL t ht ε hε
end BCCK.WhiteOccupationSectionError
