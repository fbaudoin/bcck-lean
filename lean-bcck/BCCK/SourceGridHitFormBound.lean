module
public import BCCK.SourceDiscountedHeatGrid
public import BCCK.DiscountedHeatObstacle
public import BCCK.SourceHeatUnitInterval
public import BCCK.SourceDiscountedFormEnergy

/-! # Original variational tests control the actual finite-grid hit law -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.SourceGridHitFormBound

variable {X Ω V : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω] (μ : Measure X) [SFinite μ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (d : SourceHeatKernelProperties.TransitionData μ p Ω)
  (hadapt : Adapted d.filtration d.path)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState d.law d.filtration d.path)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (j : V →L[ℝ] Lp ℝ 2 μ) (hj : Function.Injective j)
  (hassoc : ∀ f a : Lp ℝ 2 μ, (f,a) ∈ s.generator.graph ↔ ClosedFormAssociation.WeakGraph j f a)

local notation "R" => HeatRows.row μ p k.measurable k.symmetric k.chapman
local notation "grid" => SourceDiscountedHeatGrid.gridTime

include hp hu hj hassoc hadapt hsmp in
/-- The original grid has a bound linear in the norm of any genuine form test
above one on the target. The bound retains the original starting heat row. -/
theorem grid_le (δ h : ℝ≥0) (hδ : 0 < δ) (hh : 0 < h) (x : X) (N : ℕ)
    (U : Set X) (hU : MeasurableSet U) (u : V)
    (htest : ∀ᵐ y ∂μ.restrict U, 1 ≤ j u y) :
    (d.law x) {ω | ∃ n ≤ N, d.path (grid δ h n) ω ∈ U} ≤
      ENNReal.ofReal (Real.exp ((h:ℝ)*N) * ‖R δ (NNReal.coe_pos.mpr hδ) x‖ * (1+h) * ‖u‖) := by
  let : IsProbabilityMeasure (d.law x) := d.probability x
  let A := {ω | ∃ n ≤ N, d.path (grid δ h n) ω ∈ U}
  let v := R δ (NNReal.coe_pos.mpr hδ) x
  let sym : ∀ t > 0, ∀ x y, p t x y = p t y x := fun t _ x y ↦ k.symmetric t x y
  have hcon := OriginalHeatContraction.norm_apply_le μ p hp k.nonneg k.mass sym r C hu s
  have hsym := OriginalHeatContraction.inner_operator μ p hp k.nonneg k.mass sym r C hu s
  obtain ⟨g,hfeas,hg01,hgex,_,hgn⟩ := DiscountedHeatObstacle.exists_minimizer μ s.operator
    hcon hsym (SourceHeatUnitInterval.operator_unit μ p k s) h hh U hU (j u)
    ((ae_restrict_iff' hU).mp htest)
  have hh' : 0 < (h:ℝ) := NNReal.coe_pos.mpr hh
  have hd : 0 < 1-Real.exp (-(h:ℝ)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh'))
  have hQ := SourceDiscountedFormEnergy.one_step_le μ p hp k.nonneg k.mass sym r C hu s j hj hassoc h hh u
  have hsq : ‖g‖^2 ≤ (1+(h:ℝ)) * ‖u‖^2 := by
    apply hgn.trans
    apply (div_le_iff₀ hd).mpr
    apply hQ.trans
    have hs := mul_le_mul_of_nonneg_right (DiscountedFormEnergy.step_le_mul_discount (h:ℝ))
      (sq_nonneg ‖u‖)
    convert hs using 1
    ring
  have hgnorm : ‖g‖ ≤ (1+(h:ℝ))*‖u‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    refine hsq.trans ?_
    have h := mul_le_mul_of_nonneg_right (show 1+(h:ℝ) ≤ (1+(h:ℝ))^2 by nlinarith [sq_nonneg (h:ℝ)])
      (sq_nonneg ‖u‖)
    simpa only [mul_pow] using h
  let f := fun y ↦ min (1:ℝ) (max 0 (g y))
  have hfm : Measurable f := measurable_const.min (measurable_const.max (Lp.stronglyMeasurable g).measurable)
  have hf0 (y : X) : 0 ≤ f y := le_min zero_le_one (le_max_left _ _)
  have hf1 (y : X) : f y ≤ 1 := min_le_left _ _
  have hfg : f =ᵐ[μ] g := by
    filter_upwards [hg01] with y hy
    exact (congrArg (min (1:ℝ)) (max_eq_right hy.1)).trans (min_eq_right hy.2)
  have hfex : ∀ᵐ y ∂μ, Real.exp (-(h:ℝ)) * (∫ z, p h y z * f z ∂μ) ≤ f y := by
    filter_upwards [hgex,hfg,s.kernel h hh g] with y hex hfg' hk
    rw [hfg',integral_congr_ae (hfg.mono (fun z hz ↦ congrArg (fun w ↦ p h y z * w) hz)),← hk]
    exact hex
  have hfU : ∀ᵐ y ∂μ, y ∈ U → 1 ≤ f y := by
    filter_upwards [hfeas,hfg] with y hy he
    rwa [he]
  have hgpath : (fun ω ↦ f (d.path δ ω)) =ᵐ[d.law x] fun ω ↦ g (d.path δ ω) :=
    ae_of_ae_map (d.measurable_path δ).aemeasurable
      ((SourceHuntProperAssociation.map_absolutelyContinuous μ p k d δ hδ x).ae_le hfg)
  have hb := SourceDiscountedHeatGrid.grid_hit_le μ p k d hadapt hsmp δ h hδ hh x N f hfm hf0 hf1 hfex U hfU
  rw [integral_congr_ae hgpath,(SourceHuntProperAssociation.integral_eq_row_inner μ p k d δ hδ g x).2] at hb
  have hreal : (d.law x).real A ≤ Real.exp ((h:ℝ)*N)*‖v‖*(1+h)*‖u‖ := by
    have hdec := hb.trans ((real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hgnorm (norm_nonneg v)))
    apply (mul_le_mul_iff_left₀ (Real.exp_pos (-(h:ℝ)*N))).mp
    rw [mul_comm ((d.law x).real A),
      show Real.exp ((h:ℝ)*N) * ‖v‖ * (1+h) * ‖u‖ * Real.exp (-(h:ℝ)*N) =
        ‖v‖ * ((1+(h:ℝ))*‖u‖) by
      rw [show -(h:ℝ)*N = -((h:ℝ)*N) by ring,Real.exp_neg]
      field_simp]
    exact hdec
  change (d.law x) A ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top (d.law x) A)]
  exact ENNReal.ofReal_le_ofReal hreal

end BCCK.SourceGridHitFormBound
