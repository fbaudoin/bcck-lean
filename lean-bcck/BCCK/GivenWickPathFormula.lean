module

public import BCCK.IsonormalWickIsometryLaw
public import BCCK.JointLpVersion
public import BCCK.BochnerL2Sections

/-! # Scalar Wick path expectation with variance subtraction on the original samples -/

@[expose] public section
open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal
noncomputable section

namespace BCCK.GivenWickPathFormula

variable {A H Ω : Type*} [MeasurableSpace A] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [MeasurableSpace Ω] {P : Measure Ω}
  (D : IsonormalData.Data H Ω P)
  (v : A → TemporalNoise.Space H) (hv : StronglyMeasurable v)

local notation "N" => fun a ↦ D.noise (v a)
local notation "W" => PAM.WickCylinderProjection.value D.isometry (GivenWickAverage.law D)

/-- One jointly measurable version of the original noise evaluated in the path direction. -/
def observation : A × Ω → ℝ :=
  JointLpVersion.version P N (D.isometry.continuous.comp_stronglyMeasurable hv)

theorem measurable_observation : Measurable (observation D v hv) :=
  JointLpVersion.measurable_version P _ _

/-- At every path parameter the section is the original observable almost surely. -/
theorem observation_ae (a : A) :
    (fun ω ↦ observation D v hv (a,ω)) =ᵐ[P] D.W (v a) :=
  (JointLpVersion.version_ae P _ _ a).trans (D.noise_ae (v a))

/-- The original L² Wick path average has a scalar expectation representative with its
variance subtraction explicit. The path integral uses ν and leaves the noise sample fixed. -/
theorem average_ae (ν : Measure A) [IsProbabilityMeasure ν]
    (f : A → ℝ) (hf : Measurable f) (hfb : MemLp f ∞ ν)
    (M : ℝ) (hM : ∀ a, ‖v a‖ ≤ M) (β : ℝ) :
    ∀ᵐ ω ∂P,
      let g := fun a ↦ f a * Real.exp
        (β * observation D v hv (a,ω) - β ^ 2 * ‖v a‖ ^ 2 / 2)
      Integrable g ν ∧ GivenWickAverage.average D ν (β • v) f ω = ∫ a, g a ∂ν := by
  let _ : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let F := fun a ↦ f a • W ((β • v) a)
  let g := fun q : A × Ω ↦ f q.1 * Real.exp
    (β * observation D v hv q - β ^ 2 * ‖v q.1‖ ^ 2 / 2)
  have hg : Measurable g := (hf.comp measurable_fst).mul
    (((measurable_observation D v hv).const_mul β).sub
      ((((hv.norm.measurable.comp measurable_fst).pow_const 2).const_mul (β ^ 2)).div_const 2)).exp
  have hrep (a : A) : F a =ᵐ[P] fun ω ↦ g (a, ω) := by
    have hsmul := D.smul_ae β (v a)
    filter_upwards [Lp.coeFn_smul (f a) (W ((β • v) a)),
      IsonormalWickIsometryLaw.value_ae D ((β • v) a), hsmul,
      observation_ae D v hv a] with ω hF hW hβ hobs
    rw [show F a ω = f a * W ((β • v) a) ω from hF, hW]
    change D.W (β • v a) ω = β * D.W (v a) ω at hβ
    simp only [g, Pi.smul_apply, norm_smul, hβ, hobs, Real.norm_eq_abs, mul_pow, sq_abs]
  let R := ‖β‖ * M
  have hR (a : A) : ‖(β • v) a‖ ≤ R := by
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hM a) (norm_nonneg β)
  have hF : Integrable F ν := GivenWickAverage.integrable_weighted
    D ν (β • v) f (hv.const_smul β) R hR hfb
  have hn : ∀ᵐ a ∂ν, ‖F a‖ ≤ lpNorm f ∞ ν * Real.sqrt (Real.exp (R ^ 2)) := by
    filter_upwards [ae_le_lpNorm_exponent_top hfb] with a ha
    have hw : ‖W ((β • v) a)‖ ≤ Real.sqrt (Real.exp (R ^ 2)) := by
      rw [← Real.sqrt_sq (norm_nonneg (W ((β • v) a))),
        PAM.WickCylinderProjection.norm_value_sq]
      exact Real.sqrt_le_sqrt (Real.exp_le_exp.mpr (pow_le_pow_left₀
        (norm_nonneg _) (hR a) 2))
    change ‖f a • W ((β • v) a)‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul ha hw (norm_nonneg _) lpNorm_nonneg
  have hsq := BochnerL2Sections.memLp_product ν P F g (ae_of_all ν hrep) hg _ hn
  filter_upwards [(hsq.integrable (by norm_num : 1 ≤ (2 : ℝ≥0∞))).prod_left_ae,
    BochnerL2Sections.average_ae ν P F g (ae_of_all ν hrep) hF hsq] with ω hI he
  exact ⟨hI, he⟩

end BCCK.GivenWickPathFormula
