module
public import BCCK.GasketHeatKernel
public import BCCK.AssociatedFormContinuity

/-! # Exact evaluations of the original gasket heat evolution, including at initial time -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketHeatPointEvaluation
open GasketDilationSpace GasketNormalizedMeasure GasketEnergyHilbert GasketHeatEvaluation
open GasketHeatKernel

local notation "μ" => normalized
local notation "D" => Domain
local notation "j" => inclusion
local notation "H" => Lp ℝ (2:ℝ≥0∞) μ

variable (S : Semigroup)

local notation "row" => ClosedFormHeatKernel.row μ evaluation (lift S)
local notation "p" => kernel S

theorem row_ae (t : ℝ≥0) (ht : 0 < t) (x : Space) :
    (row t ht x : Space → ℝ) =ᵐ[μ] p t x := by
  have he (y : Space) : p t x y = ClosedFormHeatKernel.kernel μ evaluation (lift S) t x y := by
    change ClosedFormHeatKernel.realKernel μ evaluation (lift S) t x y = _
    rw [ClosedFormHeatKernel.realKernel_pos μ evaluation (lift S) (show 0 < (t:ℝ) from ht) x y,Real.toNNReal_coe]
  let : Measure.IsOpenPosMeasure μ := GasketInfiniteEnergyDomain.openPos
  exact (ClosedFormHeatKernel.row_ae μ j evaluation continuous_evaluation
    evaluation_ae S.operator (lift S) (comp_lift S) S.symmetric S.add t ht x).mono
    (fun y hy ↦ hy.trans (he y).symm)

theorem integral_eq_evaluation (t : ℝ≥0) (ht : 0 < t) (x : Space) (f : H) :
    (∫ y, p t x y * f y ∂μ) = evaluation x (lift S t ht f) := by
  rw [← ClosedFormHeatKernel.inner_row μ evaluation (lift S) t ht x f,
    PAM.L2Pairing.inner_eq_integral_mul]
  exact integral_congr_ae ((row_ae S t ht x).symm.mono
    (fun y hy ↦ congrArg (fun r : ℝ ↦ r * f y) hy))

/-- The whole form-domain action uses the honest continuous representative. -/
abbrev formAction :=
  AssociatedFormContraction.action j inclusion_injective S.operator S.continuous_orbit
    S.contraction S.symmetric S.add S.zero S.associated

theorem form_action_eq_lift (t : ℝ≥0) (ht : 0 < t) (u : D) :
    formAction S t u = lift S t ht (j u) := by
  apply inclusion_injective
  rw [AssociatedFormContraction.ambient_action]
  exact (DFunLike.congr_fun (comp_lift S t ht) (j u)).symm

theorem integral_eq_form_action (t : ℝ≥0) (ht : 0 < t) (x : Space) (u : D) :
    (∫ y, p t x y * (j u) y ∂μ) = evaluation x (formAction S t u) := by
  rw [integral_eq_evaluation S t ht,form_action_eq_lift S t ht u]

theorem eval_tendsto (x : Space) (u : D) :
    Tendsto (fun t : ℝ≥0 ↦ evaluation x (formAction S t u)) (𝓝 0) (𝓝 (evaluation x u)) :=
  ((evaluation x).continuous.tendsto u).comp
    (AssociatedFormContinuity.strong_at_zero j inclusion_injective S.operator S.continuous_orbit
      S.contraction S.symmetric S.add S.zero S.associated u)

theorem eval_eq_values (x : Space) (u : D) :
    evaluation x u = GasketRegularDirichletForm.values u x := rfl

theorem exists_unit_at (x : Space) :
    ∃ u : D, evaluation x u = 1 ∧ ∀ᵐ y ∂μ, (j u : Space → ℝ) y ≤ 1 := by
  obtain ⟨f,_,hr,he,_⟩ := GasketRegularDirichletForm.recurrent_cutoffs
  obtain ⟨n,hn⟩ := (he x).exists
  refine ⟨f n, (eval_eq_values x (f n)).trans hn, ?_⟩
  exact (evaluation_ae (f n)).mono (fun y hy ↦ hy.trans_le
    ((eval_eq_values y (f n)).trans_le (hr n y).2))

end BCCK.GasketHeatPointEvaluation
