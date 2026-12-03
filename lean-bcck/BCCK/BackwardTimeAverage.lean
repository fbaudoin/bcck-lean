module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Prod
/-! # Actual backward time averages and Banach-valued Lebesgue differentiation -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace BCCK.BackwardTimeAverage
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Genuine backward primitive quotients converge to the original Banach field a.e. in time. -/
theorem ae_tendsto_backward (f : ℝ → E) (hf : LocallyIntegrable f volume) :
    ∀ᵐ t, Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) •
      ((∫ r in (0 : ℝ)..t, f r) - ∫ r in (0 : ℝ)..(t - ((n : ℝ) + 1)⁻¹), f r))
      atTop (𝓝 (f t)) := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hf] with t ht
  have hδ : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hp : Tendsto (fun n : ℕ ↦ t - ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using tendsto_const_nhds.sub hδ, ?_⟩
    exact Eventually.of_forall (fun n ↦ by simp [ne_of_gt (show (0 : ℝ) < n + 1 by positivity)])
  have hlim := (ht 0).tendsto_slope.comp hp
  convert hlim using 1
  funext n
  simp only [Function.comp_apply]
  rw [slope_comm, slope]
  simp only [sub_sub_cancel, inv_inv, vsub_eq_sub]

omit [CompleteSpace E] in
/-- Every actual fixed-width backward time average is continuous. -/
theorem continuous_backward (f : ℝ → E) (hf : LocallyIntegrable f volume) (n : ℕ) :
    Continuous (fun t : ℝ ↦ ((n : ℝ) + 1) •
      ((∫ r in (0 : ℝ)..t, f r) - ∫ r in (0 : ℝ)..(t - ((n : ℝ) + 1)⁻¹), f r)) := by
  have hg (a b : ℝ) : IntervalIntegrable f volume a b :=
    intervalIntegrable_iff.mpr ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hc := intervalIntegral.continuous_primitive hg 0
  exact (hc.sub (hc.comp (continuous_id.sub continuous_const))).const_smul _

section SamplePaths
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Actual finite-interval product integrability gives locally integrable paths on one event. -/
theorem ae_locallyIntegrable (f : ℝ × Ω → E)
    (hf : ∀ n : ℕ, Integrable f ((volume.restrict (Icc (-(n : ℝ)) n)).prod μ)) :
    ∀ᵐ ω ∂μ, LocallyIntegrable (fun r ↦ f (r, ω)) volume := by
  have ha : ∀ᵐ ω ∂μ, ∀ n : ℕ,
      Integrable (fun r ↦ f (r, ω)) (volume.restrict (Icc (-(n : ℝ)) n)) :=
    ae_all_iff.mpr (fun n ↦ (hf n).prod_left_ae)
  filter_upwards [ha] with ω hω
  intro x
  obtain ⟨n, hn⟩ := exists_nat_gt (|x| + 1)
  refine ⟨Icc (-(n : ℝ)) n, Icc_mem_nhds ?_ ?_, hω n⟩
  · linarith [neg_abs_le x]
  · linarith [le_abs_self x]

end SamplePaths

end BCCK.BackwardTimeAverage
