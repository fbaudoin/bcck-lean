module

public import PAM.OperatorDuhamel
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Actual Banach resolvents of a contractive bounded-generator evolution

The resolvent is the convergent original Bochner Laplace integral. Only genuine
norm contraction of the exponential is assumed. No graph, Hilbert evaluation,
covariance bound, spectral representation or inverse is supplied as a premise.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace PAM.ContractiveEvolutionResolvent
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (A : E →L[ℂ] E)

/-- The genuine discounted original bounded-generator evolution. -/
def weighted (ℓ : ℝ) (f : E) (s : ℝ) : E :=
  Real.exp (-ℓ * s) • OperatorDuhamel.evolution A s f

theorem continuous_weighted (ℓ : ℝ) (f : E) : Continuous (weighted A ℓ f) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
    ((OperatorDuhamel.continuous_evolution A).clm_apply continuous_const)

/-- The original-space Bochner Laplace integral; its convergence is proved below. -/
def resolvent (ℓ : ℝ) (f : E) : E := ∫ s in Ioi (0 : ℝ), weighted A ℓ f s

/-- The actual original bounded generator after subtraction of a scalar discount. -/
def shifted (ℓ : ℝ) : E →L[ℂ] E := A - ℓ • ContinuousLinearMap.id ℂ E

theorem hasDerivAt_weighted (ℓ : ℝ) (f : E) (s : ℝ) :
    HasDerivAt (weighted A ℓ f) (shifted A ℓ (weighted A ℓ f s)) s := by
  have hv : HasDerivAt (fun r ↦ OperatorDuhamel.evolution A r f)
      (A (OperatorDuhamel.evolution A s f)) s :=
    ((ContinuousLinearMap.apply ℂ E f).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (OperatorDuhamel.hasDerivAt_left A s)
  have hw := ((hasDerivAt_const s (-ℓ)).mul (hasDerivAt_id s)).exp.smul hv
  convert hw using 1
  · rfl
  · simp only [shifted, weighted, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      zero_mul, zero_add, mul_one, ContinuousLinearMap.map_smul_of_tower,
      smul_smul, Pi.mul_apply, id_eq]
    module

variable (hcontract : ∀ (s : ℝ), 0 ≤ s → ∀ f : E, ‖OperatorDuhamel.evolution A s f‖ ≤ ‖f‖)
include hcontract

omit [CompleteSpace E] in
theorem norm_weighted_le (ℓ : ℝ) (f : E) (s : ℝ) (hs : 0 ≤ s) :
    ‖weighted A ℓ f s‖ ≤ Real.exp (-ℓ * s) * ‖f‖ := by
  rw [weighted, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (hcontract s hs f) (Real.exp_pos _).le

/-- Convergence in the actual complete original norm, before any evaluation or inverse claim. -/
theorem integrable_weighted (ℓ : ℝ) (hℓ : 0 < ℓ) (f : E) :
    IntegrableOn (weighted A ℓ f) (Ioi (0 : ℝ)) := by
  apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hℓ) 0).mul_const ‖f‖).mono'
    (continuous_weighted A ℓ f).aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact norm_weighted_le A hcontract ℓ f s hs.le

omit [CompleteSpace E] in
theorem weighted_tendsto_zero (ℓ : ℝ) (hℓ : 0 < ℓ) (f : E) :
    Tendsto (weighted A ℓ f) atTop (𝓝 0) := by
  have he := (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hℓ))).mul_const ‖f‖
  simp only [zero_mul] at he
  apply squeeze_zero_norm' _ he
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  exact norm_weighted_le A hcontract ℓ f s hs

/-- The convergent original Laplace integral satisfies the genuine resolvent equation. -/
theorem resolvent_equation (ℓ : ℝ) (hℓ : 0 < ℓ) (f : E) :
    A (resolvent A ℓ f) = ℓ • resolvent A ℓ f - f := by
  have hi := (shifted A ℓ).integrable_comp (integrable_weighted A hcontract ℓ hℓ f)
  have hf := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun s _ ↦ hasDerivAt_weighted A ℓ f s) hi
      (weighted_tendsto_zero A hcontract ℓ hℓ f)
  have hz : weighted A ℓ f 0 = f := by
    simp only [weighted, mul_zero, Real.exp_zero, one_smul,
      OperatorDuhamel.evolution, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
  rw [hz, zero_sub] at hf
  rw [(shifted A ℓ).integral_comp_comm (integrable_weighted A hcontract ℓ hℓ f)] at hf
  change A (resolvent A ℓ f) - ℓ • resolvent A ℓ f = -f at hf
  calc
    _ = -f + ℓ • resolvent A ℓ f := sub_eq_iff_eq_add.mp hf
    _ = _ := by abel

/-- Exact original-norm positive-discount bound. -/
theorem norm_resolvent_le (ℓ : ℝ) (hℓ : 0 < ℓ) (f : E) :
    ‖resolvent A ℓ f‖ ≤ ℓ⁻¹ * ‖f‖ := by
  have he : (∫ s in Ioi (0 : ℝ), Real.exp (-ℓ * s)) = ℓ⁻¹ := by
    rw [integral_exp_mul_Ioi (neg_neg_of_pos hℓ) 0]
    simp
  calc
    _ ≤ ∫ s in Ioi (0 : ℝ), ‖weighted A ℓ f s‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioi (0 : ℝ), Real.exp (-ℓ * s) * ‖f‖ := by
      apply integral_mono_ae (integrable_weighted A hcontract ℓ hℓ f).norm
        ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hℓ) 0).mul_const ‖f‖)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact norm_weighted_le A hcontract ℓ f s hs.le
    _ = _ := by rw [integral_mul_const, he]

end PAM.ContractiveEvolutionResolvent
