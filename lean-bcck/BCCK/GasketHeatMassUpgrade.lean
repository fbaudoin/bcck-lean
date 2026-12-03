module
public import BCCK.GasketHeatPointEvaluation

/-! # Pointwise conservation from the initial form evaluations and row mass transport -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketHeatMassUpgrade
open GasketDilationSpace GasketNormalizedMeasure GasketHeatPointEvaluation GasketHeatKernel
open GasketEnergyHilbert GasketHeatEvaluation

local notation "μ" => normalized
local notation "j" => GasketEnergyHilbert.inclusion

variable (S : Semigroup)
local notation "p" => kernel S

def rowMass (t : ℝ) (x : Space) : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (p t x y) ∂μ

theorem row_integrable (t : ℝ) (ht : 0 < t) (x : Space) (h : rowMass S t x ≠ ∞) :
    Integrable (p t x) μ := by
  have hm : Measurable (p t x) :=
    (measurable_kernel S).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hi := integrable_toReal_of_lintegral_ne_top hm.ennreal_ofReal.aemeasurable h
  have he (y : Space) : (ENNReal.ofReal (p t x y)).toReal = p t x y :=
    ENNReal.toReal_ofReal (nonnegative_kernel S t ht x y)
  simpa only [he] using hi

theorem row_integral (t : ℝ) (ht : 0 < t) (x : Space) :
    (∫ y, p t x y ∂μ) = (rowMass S t x).toReal := by
  have hm : AEMeasurable (fun y ↦ ENNReal.ofReal (p t x y)) μ :=
    ((measurable_kernel S).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).ennreal_ofReal.aemeasurable
  have he (y : Space) : (ENNReal.ofReal (p t x y)).toReal = p t x y :=
    ENNReal.toReal_ofReal (nonnegative_kernel S t ht x y)
  simpa only [rowMass, he] using
    (integral_toReal hm (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)))

theorem eval_le_rowMass (t : ℝ≥0) (ht : 0 < t) (x : Space)
    (h : rowMass S t x ≠ ∞) (u : Domain) (hu : ∀ᵐ y ∂μ, (j u : Space → ℝ) y ≤ 1) :
    evaluation x (formAction S t u) ≤ (rowMass S t x).toReal := by
  rw [← integral_eq_form_action S t ht x u, ← row_integral S (t:ℝ) ht x]
  have hi : Integrable (fun y ↦ p t x y * (j u) y) μ := by
    have hrow := row_ae S t ht x
    exact (PAM.L2Pairing.integrable_mul _ _).congr (hrow.mono
      (fun y hy ↦ congrArg (fun z : ℝ ↦ z * (j u) y) hy))
  apply integral_mono_ae hi (row_integrable S (t:ℝ) ht x h)
  filter_upwards [hu] with y hy
  exact mul_le_of_le_one_right (nonnegative_kernel S (t:ℝ) ht x y) hy

/-- The pointwise small-time form recovery excludes a deficit at any starting point. -/
theorem rowMass_eq_one
    (hle : ∀ t > 0, ∀ x : Space, rowMass S t x ≤ 1)
    (hadd : ∀ s > 0, ∀ t > 0, ∀ x : Space, rowMass S (s+t) x = rowMass S s x)
    (t : ℝ) (ht : 0 < t) (x : Space) : rowMass S t x = 1 := by
  let m := rowMass S t x
  have hm : m ≠ ∞ := ((hle t ht x).trans_lt ENNReal.one_lt_top).ne
  obtain ⟨u,hu,hbound⟩ := exists_unit_at x
  have hlim : Tendsto (fun s : ℝ≥0 ↦ evaluation x (formAction S s u))
      (𝓝[>] (0:ℝ≥0)) (𝓝 1) := by
    rw [← hu]
    exact (eval_tendsto S x u).mono_left nhdsWithin_le_nhds
  have hlow : 1 ≤ m.toReal := by
    apply le_of_tendsto hlim
    have hI : Iio t.toNNReal ∈ 𝓝 (0:ℝ≥0) := Iio_mem_nhds (Real.toNNReal_pos.mpr ht)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hI,
      self_mem_nhdsWithin (s := Ioi (0:ℝ≥0))] with s hs hs₀
    have hst : (s:ℝ) < t := (show (s:ℝ) < (t.toNNReal:ℝ) from hs).trans_eq (Real.coe_toNNReal _ ht.le)
    have hs₁ : 0 < (s:ℝ) := hs₀
    have hsum := hadd (s:ℝ) hs₁ (t-s) (sub_pos.mpr hst) x
    have he : (s:ℝ)+(t-(s:ℝ)) = t := by ring
    rw [he] at hsum
    have htopp : rowMass S s x ≠ ∞ := hsum ▸ hm
    exact (eval_le_rowMass S s hs₀ x htopp u hbound).trans_eq (congrArg ENNReal.toReal hsum.symm)
  apply le_antisymm (hle t ht x)
  simpa only [ENNReal.ofReal_one, ENNReal.ofReal_toReal hm] using ENNReal.ofReal_le_ofReal hlow

end BCCK.GasketHeatMassUpgrade
