module
public import BCCK.FundamentalWhiteExactRecurrence
public import Mathlib.Topology.Semicontinuity.Basic

/-! # Measurability of the actual white factorial-norm supremum -/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.FundamentalWhiteExactRecurrence

private theorem lsc_indicator (U : Set ℝ) (hU : IsOpen U) (F : ℝ → ℝ≥0∞)
    (hF : ContinuousOn F U) : LowerSemicontinuous (U.indicator F) := by
  apply lowerSemicontinuous_iff_le_liminf.mpr
  intro t
  by_cases ht : t ∈ U
  · have h := (hF t ht).continuousAt (hU.mem_nhds ht)
    have he : F =ᶠ[𝓝 t] U.indicator F := by
      filter_upwards [hU.mem_nhds ht] with x hx
      exact (indicator_of_mem hx _).symm
    exact (h.congr he).lowerSemicontinuousAt.le_liminf
  · rw [indicator_of_notMem ht]
    exact bot_le

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (β : ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (hc : ∀ x y, ContinuousOn (fun t : ℝ ↦ p t x y) (Ioi 0))

local notation "P" => WhiteHeatChainMeasure.tuple μ
local notation "E" => FundamentalWhiteEnergy.energy μ p β
local notation "M" => energySup μ p β
local notation "W" => WhiteHeatChainRecursion.chain p

omit [MeasurableSpace X] [SigmaFinite μ] in
include hc in
private theorem chain_square_lsc (n : ℕ) (x y : X) (w : Fin n → ℝ × X) :
    LowerSemicontinuous (fun T : ℝ ↦ if 0 < T then
      ENNReal.ofReal (W (fun s z ↦ p s z y) β n w T x ^ 2) else 0) := by
  cases n with
  | zero =>
    change LowerSemicontinuous ((Ioi (0:ℝ)).indicator (fun T ↦ ENNReal.ofReal (p T x y ^ 2)))
    exact lsc_indicator _ isOpen_Ioi _ (ENNReal.continuous_ofReal.comp_continuousOn ((hc x y).pow 2))
  | succ n =>
    let a := (w (Fin.last n)).1
    let z := (w (Fin.last n)).2
    let F : ℝ → ℝ≥0∞ := fun T ↦ ENNReal.ofReal ((β * p (T-a) x z *
      W (fun s u ↦ p s u y) β n (fun i ↦ w i.castSucc) a z)^2)
    let U : Set ℝ := {T | 0 < a ∧ a < T}
    have hF : ContinuousOn F U := by
      have hshift : ContinuousOn (fun T : ℝ ↦ p (T-a) x z) U :=
        (hc x z).comp (continuous_id.sub continuous_const).continuousOn
          (fun T hT ↦ sub_pos.mpr hT.2)
      exact ENNReal.continuous_ofReal.comp_continuousOn
        ((continuousOn_const.mul hshift |>.mul continuousOn_const).pow 2)
    have hU : IsOpen U := by
      by_cases h : 0 < a
      · simpa only [U,h,true_and,id_eq] using (isOpen_lt (continuous_const (y := a)) continuous_id)
      · simp [U,h]
    convert lsc_indicator U hU F hF using 1
    funext T
    by_cases h : T ∈ U
    · have hp : 0 < T := h.1.trans h.2
      rw [ite_eq_left hp,indicator_of_mem h]
      change _ = F T
      have h' : 0 < (w (Fin.last n)).1 ∧ (w (Fin.last n)).1 < T := h
      simp only [F,WhiteHeatChainRecursion.chain,ite_eq_left h',a,z]
    · rw [indicator_of_notMem h]
      simp [WhiteHeatChainRecursion.chain,show ¬(0 < (w (Fin.last n)).1 ∧
        (w (Fin.last n)).1 < T) from h]

omit [SigmaFinite μ] in
include heat hc in
theorem lowerSemicontinuous_energy (n : ℕ) (x y : X) :
    LowerSemicontinuous (fun T : ℝ ↦ if 0 < T then E n T x y else 0) := by
  let f (T : ℝ) (w : Fin n → ℝ × X) := if 0 < T then
      ENNReal.ofReal (W (fun s z ↦ p s z y) β n w T x ^ 2) else 0
  have he : (fun T : ℝ ↦ if 0 < T then E n T x y else 0) = fun T ↦ ∫⁻ w, f T w ∂P n := by
    funext T
    by_cases h : 0 < T <;> simp [f,h,FundamentalWhiteEnergy.energy]
  rw [he]
  apply lowerSemicontinuous_iff_le_liminf.mpr
  intro T
  refine (lintegral_mono (μ := P n) (fun w ↦ (chain_square_lsc p β hc n x y w).le_liminf T)).trans ?_
  have hi : Measurable (Function.uncurry (fun s z ↦ p s z y)) :=
    heat.measurable.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  apply lintegral_liminf_le
  intro s
  by_cases h : 0 < s
  · simpa only [f,ite_eq_left h,Function.comp_apply,id_eq] using ((((WhiteHeatChainRecursion.measurable_chain p (fun t z ↦ p t z y) β heat.measurable hi n).comp
      (measurable_const.prodMk measurable_const |>.prodMk measurable_id)).pow_const 2).ennreal_ofReal)
  · simpa only [f,ite_eq_right h] using (measurable_const (a := (0:ℝ≥0∞)) :
      Measurable (fun _ : Fin n → ℝ × X ↦ (0:ℝ≥0∞)))

omit [SigmaFinite μ] in
include heat hc in
theorem measurable_positive_energySup (n : ℕ) :
    Measurable (fun T : ℝ ↦ if 0 < T then M n T else 0) := by
  have he : (fun T : ℝ ↦ if 0 < T then M n T else 0) =
      fun T ↦ ⨆ x : X, ⨆ y : X, if 0 < T then E n T x y else 0 := by
    funext T
    by_cases h : 0 < T <;> simp [h,energySup]
  rw [he]
  exact (lowerSemicontinuous_iSup fun x ↦ lowerSemicontinuous_iSup fun y ↦
    lowerSemicontinuous_energy μ p β heat hc n x y).measurable

end BCCK.FundamentalWhiteExactRecurrence
