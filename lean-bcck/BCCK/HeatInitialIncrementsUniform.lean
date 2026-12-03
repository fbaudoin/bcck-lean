module

public import BCCK.HeatInitialIncrements

/-! # A uniform deterministic heat-increment constant at a fixed initial norm cap -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace BCCK.HeatInitialIncrementsUniform

/-- A deterministic increment constant for the numeric heat and wBE parameters. -/
def coefficient (r dw q c C T κ W θ M : ℝ) : ℝ :=
  1 + (W*T^(-κ/dw)+2)*M +
    (2*SourceHeatWeightedTimeIncrement.coefficient r q c C θ+2)*M*T^(-θ)

theorem coefficient_pos (r dw q c C T κ W θ M : ℝ)
    (hc : 0 < c) (hC : 0 < C) (hT : 0 < T) (hW : 0 ≤ W) (hM : 0 ≤ M) (hθ : θ < 1) :
    0 < coefficient r dw q c C T κ W θ M := by
  have hK := SourceHeatWeightedTimeIncrement.coefficient_pos r q c C θ hc hC hθ
  have ht₁ := Real.rpow_nonneg hT.le (-κ/dw)
  have ht₂ := Real.rpow_nonneg hT.le (-θ)
  unfold coefficient
  positivity

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (r dw q c C : ℝ) (hr : 0 ≤ r) (hdw : 0 < dw) (hq : 0 < q)
  (hc : 0 < c) (hC : 0 < C)
  (hlower : ∀ t > 0, ∀ x z, c*t^(-r)*Real.exp (-(C*(dist x z^dw/t)^q)) ≤ p t x z)
  (hupper : ∀ t > 0, ∀ x z, p t x z ≤ C*t^(-r)*Real.exp (-(c*(dist x z^dw/t)^q)))
  (s : SourceHeatKernelProperties.SemigroupData μ p)

include k hr hdw hq hc hC hlower hupper s in
/-- The same bound applies to all initial profiles with a specified essential norm cap. -/
theorem source_bound_fixed (T κ W θ ξ M : ℝ) (hT : 0 < T)
    (hξ : 0 < ξ) (hξκ : ξ ≤ κ) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hW : 0 ≤ W) (hM : 0 ≤ M)
    (hw : HeatSpatialSmoothing.WeakBakryEmery μ p κ dw W) :
    ∀ (f : X → ℝ), MemLp f ∞ μ → lpNorm f ∞ μ ≤ M →
      ∀ t s, T ≤ t → T ≤ s → ∀ x y,
      |HeatInitialProfile.value μ p f t x - HeatInitialProfile.value μ p f s y| ≤
        coefficient r dw q c C T κ W θ M*(|t-s|^θ+dist x y^ξ) := by
  let K := SourceHeatWeightedTimeIncrement.coefficient r q c C θ
  have hK := SourceHeatWeightedTimeIncrement.coefficient_pos r q c C θ hc hC hθ1
  let d := HeatKernelFractionalPower.dilation q c C θ
  have hd := HeatKernelFractionalPower.one_le_dilation q c C θ hq hc hC hθ1
  have hk := SourceHeatWeightedTimeIncrement.bound_fixed
    μ p k r dw q c C hr hq hc hC hlower hupper s θ hθ hθ1
  let Aₓ := (W*T^(-κ/dw)+2)*M
  let Aₜ := (2*K+2)*M*T^(-θ)
  have hW' : 0 ≤ W*T^(-κ/dw)+2 :=
    add_nonneg (mul_nonneg hW (Real.rpow_nonneg hT.le _)) zero_le_two
  have hK' : 0 ≤ 2*K+2 := by positivity
  have hTx : 0 ≤ Aₓ := mul_nonneg hW' hM
  have hTt : 0 ≤ Aₜ := mul_nonneg (mul_nonneg hK' hM) (Real.rpow_nonneg hT.le _)
  intro f hf hFm t u ht hu x y
  change _ ≤ (1+Aₓ+Aₜ)*_
  let m := HeatInitialProfile.value μ p f
  have hspace : |m t x-m t y| ≤ Aₓ*dist x y^ξ := by
    apply (HeatInitialIncrements.space_bound μ p k f hf T κ dw W ξ hT hdw hξ hξκ hW hw
      t ht x y).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFm hW')
      (Real.rpow_nonneg dist_nonneg _)
  have before (a b : ℝ) (ha : T ≤ a) (hab : a ≤ b) :
      |m b y-m a y| ≤ Aₜ*(b-a)^θ := by
    apply (HeatInitialIncrements.time_bound μ p k f hf T θ K d hT hθ.le hK.le hd hk a b ha hab y).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFm hK') (Real.rpow_nonneg hT.le _))
      (Real.rpow_nonneg (sub_nonneg.mpr hab) _)
  have htime : |m t y-m u y| ≤ Aₜ*|t-u|^θ := by
    rcases le_total u t with h | h
    · simpa only [abs_of_nonneg (sub_nonneg.mpr h)] using before u t hu h
    · rw [abs_sub_comm (m t y), abs_sub_comm t, abs_of_nonneg (sub_nonneg.mpr h)]
      exact before t u ht h
  calc
    _ ≤ |m t x-m t y| + |m t y-m u y| := abs_sub_le _ _ _
    _ ≤ Aₓ*dist x y^ξ+Aₜ*|t-u|^θ := add_le_add hspace htime
    _ ≤ (1+Aₓ+Aₜ)*dist x y^ξ+(1+Aₓ+Aₜ)*|t-u|^θ :=
      add_le_add (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _))
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg _) _))
    _ = _ := by ring

include k hr hdw hq hc hC hlower hupper s in
theorem source_bound (T κ W θ ξ M : ℝ) (hT : 0 < T)
    (hξ : 0 < ξ) (hξκ : ξ ≤ κ) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hW : 0 ≤ W) (hM : 0 ≤ M)
    (hw : HeatSpatialSmoothing.WeakBakryEmery μ p κ dw W) :
    ∃ A > 0, ∀ (f : X → ℝ), MemLp f ∞ μ → lpNorm f ∞ μ ≤ M →
      ∀ t s, T ≤ t → T ≤ s → ∀ x y,
      |HeatInitialProfile.value μ p f t x - HeatInitialProfile.value μ p f s y| ≤
        A*(|t-s|^θ+dist x y^ξ) :=
  ⟨coefficient r dw q c C T κ W θ M,
    coefficient_pos r dw q c C T κ W θ M hc hC hT hW hM hθ1,
    source_bound_fixed μ p k r dw q c C hr hdw hq hc hC hlower hupper s T κ W θ ξ M
      hT hξ hξκ hθ hθ1 hW hM hw⟩

end BCCK.HeatInitialIncrementsUniform
