module

public import BCCK.PositivePartEnergyDerivative
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The weak caloric maximum argument on the actual restricted L² -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace
noncomputable section

namespace BCCK.WeakCaloricMaximum

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A weak time derivative pairing nonpositively with the positive part
makes its squared norm nonincreasing throughout the open interval. -/
theorem antitone_energy (f a : ℝ → Lp ℝ 2 μ) (s t : ℝ)
    (hder : ∀ v ∈ Ioo s t, ∀ g,
      HasDerivWithinAt (fun q ↦ inner ℝ (f q) g) (inner ℝ (a v) g) (Ioo s t) v)
    (hsign : ∀ v ∈ Ioo s t, inner ℝ (a v) (Lp.posPart (f v)) ≤ 0) :
    AntitoneOn (fun q ↦ ‖Lp.posPart (f q)‖^2) (Ioo s t) := by
  let F := fun q ↦ ‖Lp.posPart (f q)‖^2
  let D := fun q ↦ 2 * inner ℝ (a q) (Lp.posPart (f q))
  have hF : ∀ q ∈ Ioo s t, HasDerivWithinAt F (D q) (Ioo s t) q :=
    fun q hq ↦ PositivePartEnergyDerivative.hasDerivWithinAt f (a q) _ q (hder q hq)
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo s t)
    (fun q hq ↦ (hF q hq).continuousWithinAt)
  · simpa only [isOpen_Ioo.interior_eq] using hF
  · intro q hq
    rw [isOpen_Ioo.interior_eq] at hq
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hsign q hq)

/-- Antitonicity passes to the initial boundary when the original
restricted spatial curve has a strong limit there. -/
theorem energy_le_initial (f a : ℝ → Lp ℝ 2 μ) (s t : ℝ) (hst : s < t)
    (hder : ∀ v ∈ Ioo s t, ∀ g,
      HasDerivWithinAt (fun q ↦ inner ℝ (f q) g) (inner ℝ (a v) g) (Ioo s t) v)
    (hsign : ∀ v ∈ Ioo s t, inner ℝ (a v) (Lp.posPart (f v)) ≤ 0)
    (f₀ : Lp ℝ 2 μ) (hinit : Tendsto f (𝓝[Ioo s t] s) (𝓝 f₀))
    (v : ℝ) (hv : v ∈ Ioo s t) :
    ‖Lp.posPart (f v)‖^2 ≤ ‖Lp.posPart f₀‖^2 := by
  let : NeBot (𝓝[Ioo s t] s) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hst.ne]; exact ⟨le_rfl,hst.le⟩)
  have hCont : Continuous (Lp.posPart : Lp ℝ 2 μ → Lp ℝ 2 μ) :=
    Lp.lipschitzWith_pos_part.continuous_compLp (max_eq_right le_rfl)
  apply ge_of_tendsto (((hCont.tendsto _).comp hinit).norm.pow 2)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hv.1).filter_mono (nhdsWithin_le_nhds (s := Ioo s t))] with q hq hqv
  exact antitone_energy f a s t hder hsign hq hv hqv.le

/-- A vanishing positive part at the initial boundary implies the literal
almost-everywhere nonpositivity of every subsequent original time section. -/
theorem ae_nonpos (f a : ℝ → Lp ℝ 2 μ) (s t : ℝ) (hst : s < t)
    (hder : ∀ v ∈ Ioo s t, ∀ g,
      HasDerivWithinAt (fun q ↦ inner ℝ (f q) g) (inner ℝ (a v) g) (Ioo s t) v)
    (hsign : ∀ v ∈ Ioo s t, inner ℝ (a v) (Lp.posPart (f v)) ≤ 0)
    (hinit : Tendsto (fun q ↦ ‖Lp.posPart (f q)‖) (𝓝[Ioo s t] s) (𝓝 0))
    (v : ℝ) (hv : v ∈ Ioo s t) : ∀ᵐ x ∂μ, f v x ≤ 0 := by
  let : NeBot (𝓝[Ioo s t] s) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hst.ne]; exact ⟨le_rfl,hst.le⟩)
  have hM := antitone_energy f a s t hder hsign
  have h0 : ‖Lp.posPart (f v)‖^2 ≤ 0 := by
    have hinitSq : Tendsto (fun q ↦ ‖Lp.posPart (f q)‖^2) (𝓝[Ioo s t] s) (𝓝 0) := by
      simpa only [zero_pow (by decide : 2 ≠ 0)] using hinit.pow 2
    apply ge_of_tendsto hinitSq
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hv.1).filter_mono (nhdsWithin_le_nhds (s := Ioo s t))] with q hq hqv
    exact hM hq hv hqv.le
  have hz : Lp.posPart (f v) = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (Lp.posPart (f v))])
  filter_upwards [Lp.coeFn_posPart (f v),Lp.coeFn_zero ℝ 2 μ] with x hx hx0
  rw [hz,hx0,Pi.zero_apply] at hx
  exact le_trans (le_max_left _ _) hx.symm.le

end BCCK.WeakCaloricMaximum
