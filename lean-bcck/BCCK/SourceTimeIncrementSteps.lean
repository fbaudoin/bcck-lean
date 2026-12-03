module
public import BCCK.HeatAbsoluteTimeDifference
public import BCCK.HeatInitialIncrements

/-! # The literal heat-norm and deterministic-increment time cases -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
set_option quotPrecheck false

namespace BCCK.SourceTimeIncrementSteps

/-- The source heat-row power decreases as the positive time increases. -/
theorem row_power (r γ s t : ℝ) (hγr : 2*γ ≤ r) (hs : 0 < s) (hst : s ≤ t) :
    t^(γ-r/2) ≤ s^(γ-r/2) :=
  Real.rpow_le_rpow_of_nonpos hs hst (by linarith)

/-- The large-time branch has a normalized lag strictly larger than one. -/
theorem large_ratio (s t : ℝ) (hs : 0 < s) (hrt : 2*s < t) :
    1 < (t-s)/s := (lt_div_iff₀ hs).mpr (by linarith)

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ) (heat : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hC : 0 ≤ C) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))

include hC in
/-- The unweighted two-row triangle bound in the full positive-color Sobolev space. -/
theorem colored_triangle (γ : ℝ) (hγ : 0 < γ) (hγr : 2*γ < r) :
    ∃ M : ℝ, 0 < M ∧ ∀ s t : ℝ, ∀ hs : 0 < s, ∀ hst : s ≤ t, ∀ x : X,
      ‖HeatAbsoluteTimeDifference.element μ p heat.measurable heat.nonneg heat.mass
        heat.symmetric heat.chapman r C hu γ hγ hγr s t hs (hs.trans_le hst) x‖ ≤
        M*s^(γ-r/2) := by
  let N := RieszHeatRows.normConstant γ r C+1
  have hN : 0 < N := by dsimp [N,RieszHeatRows.normConstant]; positivity
  have hrow (a : ℝ) (ha : 0 < a) (x : X) :
      ‖RieszHeatRows.row μ p heat.measurable heat.nonneg heat.mass heat.symmetric heat.chapman
        r C hu γ hγ hγr a ha x‖ ≤ N*a^(γ-r/2) := by
    apply (RieszHeatRows.norm_row_le μ p heat.measurable heat.nonneg heat.mass heat.symmetric
      heat.chapman r C hu γ hγ hγr hC a ha x).trans
    exact mul_le_mul_of_nonneg_right (by dsimp only [N]; linarith) (Real.rpow_nonneg ha.le _)
  refine ⟨2*N,by positivity,?_⟩
  intro s t hs hst x
  have ht := hs.trans_le hst
  have h := HeatAbsoluteTimeDifference.norm_element_le_majorant μ p heat.measurable heat.nonneg
    heat.mass heat.symmetric heat.chapman r C hu γ hγ hγr s t hs ht x t s 1 ht hs zero_le_one
    (fun z ↦ by simpa using HeatAbsoluteTimeDifference.value_le p heat.nonneg s t hs ht x z)
  rw [one_mul] at h
  have htp := mul_le_mul_of_nonneg_left (row_power r γ s t hγr.le hs hst) hN.le
  exact (h.trans (add_le_add ((hrow t ht x).trans htp) (hrow s hs x))).trans_eq (by ring)

include hu in
omit hC in
/-- The identical unweighted triangle step on the actual order-zero spatial L² rows. -/
theorem white_triangle (hr : 0 ≤ r) :
    ∃ M : ℝ, 0 < M ∧ ∀ s t : ℝ, ∀ hs : 0 < s, ∀ hst : s ≤ t, ∀ x : X,
      ‖HeatAbsoluteTimeDifference.whiteVector μ p heat.measurable heat.symmetric heat.chapman
        s t hs (hs.trans_le hst) x‖ ≤ M*s^(-r/2) := by
  obtain ⟨N,hN,hrow⟩ := InverseHeatRows.uniform_zero_bound μ p heat.measurable heat.nonneg
    heat.mass heat.symmetric r C hu heat.chapman
  simp only [OriginalInverseReal.norm_ofReal] at hrow
  refine ⟨2*N,by positivity,?_⟩
  intro s t hs hst x
  have ht := hs.trans_le hst
  have h := HeatAbsoluteTimeDifference.norm_whiteVector_le_majorant μ p heat.measurable
    heat.nonneg heat.symmetric heat.chapman s t hs ht x t s 1 ht hs zero_le_one
    (fun z ↦ by simpa using HeatAbsoluteTimeDifference.value_le p heat.nonneg s t hs ht x z)
  rw [one_mul] at h
  have he : -r/2 ≤ 0 := by linarith
  have ht0 := Real.rpow_le_rpow_of_nonpos hs hst he
  have htp := mul_le_mul_of_nonneg_left ht0 hN.le
  exact (h.trans (add_le_add ((hrow t ht x).trans htp) (hrow s hs x))).trans_eq (by ring)

include heat in
omit [SFinite μ] in
/-- Conservativeness gives the stated deterministic increment bound in the large-time branch. -/
theorem initial_large (f : X → ℝ) (hf : MemLp f ∞ μ) (a s t θ : ℝ)
    (ha : 0 < a) (has : a ≤ s) (hst : 2*s < t) (hθ : 0 ≤ θ) (x : X) :
    |HeatInitialProfile.value μ p f t x-HeatInitialProfile.value μ p f s x| ≤
      2*lpNorm f ∞ μ*a^(-θ)*(t-s)^θ := by
  have hs := ha.trans_le has
  have ht : 0 < t := by linarith
  have hδ : a ≤ t-s := by linarith
  have hpow : 1 ≤ a^(-θ)*(t-s)^θ := calc
    1 = a^(-θ)*a^θ := by rw [← Real.rpow_add ha,neg_add_cancel,Real.rpow_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le hδ hθ) (Real.rpow_nonneg ha.le _)
  have hm : 0 ≤ 2*lpNorm f ∞ μ := mul_nonneg (by norm_num) lpNorm_nonneg
  calc
    _ ≤ |HeatInitialProfile.value μ p f t x|+|HeatInitialProfile.value μ p f s x| := abs_sub _ _
    _ ≤ lpNorm f ∞ μ+lpNorm f ∞ μ := add_le_add
      (HeatInitialProfile.abs_value_le μ p heat.nonneg heat.mass f hf t ht x)
      (HeatInitialProfile.abs_value_le μ p heat.nonneg heat.mass f hf s hs x)
    _ = (2*lpNorm f ∞ μ)*1 := by ring
    _ ≤ (2*lpNorm f ∞ μ)*(a^(-θ)*(t-s)^θ) := mul_le_mul_of_nonneg_left hpow hm
    _ = _ := by ring

end BCCK.SourceTimeIncrementSteps
