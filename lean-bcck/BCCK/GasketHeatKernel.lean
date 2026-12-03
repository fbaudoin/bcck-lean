module
public import BCCK.GasketHeatEvaluation
public import BCCK.AssociatedHeatKernel

/-! # The original normalized infinite-gasket heat kernel from its associated semigroup -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal InnerProductSpace BCCK.GasketDilationSpace
noncomputable section
namespace BCCK.GasketHeatKernel
open GasketDilationSpace GasketNormalizedMeasure GasketHeatEvaluation
open GasketDimensions GasketLocalResistance

local notation "μ" => normalized
local notation "H" => Lp ℝ (2:ℝ≥0∞) normalized
local notation "j" => GasketEnergyHilbert.inclusion
local notation "B" => GasketBallVolume.ball
local instance : Measure.IsOpenPosMeasure μ := GasketInfiniteEnergyDomain.openPos

/-- The hypotheses on an actual semigroup whose full generator graph is associated
to the original gasket form. -/
structure Semigroup where
  operator : ℝ≥0 → H →L[ℝ] H
  continuous_orbit : ∀ f, Continuous (fun t ↦ operator t f)
  contraction : ∀ t f, ‖operator t f‖ ≤ ‖f‖
  symmetric : ∀ t f g, inner ℝ (operator t f) g = inner ℝ f (operator t g)
  add : ∀ t s, (operator t).comp (operator s) = operator (t+s)
  zero : operator 0 = ContinuousLinearMap.id ℝ H
  associated : ∀ f a : H, SemigroupGeneratorGraph.HasRightDerivative operator f a ↔
    ClosedFormAssociation.WeakGraph j f a
  positive : ∀ t f, (∀ᵐ x ∂μ, 0 ≤ f x) → ∀ᵐ x ∂μ, 0 ≤ operator t f x

variable (S : Semigroup)

/-- Positive-time lift of the original operator into the concrete gasket form. -/
abbrev lift := ClosedFormHeatSmoothing.lift S.operator S.continuous_orbit S.contraction
  S.symmetric S.add S.zero j GasketEnergyHilbert.inclusion_injective S.associated

theorem comp_lift (t : ℝ≥0) (ht : 0 < t) : (j).comp (lift S t ht) = S.operator t :=
  ClosedFormHeatSmoothing.comp_lift S.operator S.continuous_orbit S.contraction
    S.symmetric S.add S.zero j GasketEnergyHilbert.inclusion_injective S.associated t ht

/-- The original semigroup's actual heat kernel, with the prescribed real-time zero extension. -/
abbrev kernel : ℝ → Space → Space → ℝ :=
  ClosedFormHeatKernel.realKernel μ evaluation (lift S)

theorem continuousOn_kernel :
    ContinuousOn (fun z : ℝ × (Space × Space) ↦ kernel S z.1 z.2.1 z.2.2)
      {z | 0 < z.1} :=
  ClosedFormHeatKernel.continuousOn_realKernel μ j evaluation continuous_evaluation evaluation_ae
    S.operator (lift S) (comp_lift S) S.symmetric S.add S.continuous_orbit S.contraction

theorem continuous_slice (t : ℝ) (ht : 0 < t) :
    Continuous (fun z : Space × Space ↦ kernel S t z.1 z.2) := by
  have h := (continuousOn_kernel S).comp_continuous
    (continuous_const.prodMk (continuous_id : Continuous (fun z : Space × Space ↦ z)))
    (fun _ ↦ ht)
  simpa only [Function.comp_def, id_eq] using h

theorem measurable_kernel :
    Measurable (fun z : ℝ × (Space × Space) ↦ kernel S z.1 z.2.1 z.2.2) :=
  ClosedFormHeatKernel.measurable_realKernel μ j evaluation continuous_evaluation evaluation_ae
    S.operator (lift S) (comp_lift S) S.symmetric S.add S.continuous_orbit S.contraction

theorem symmetric_kernel (t : ℝ) (x y : Space) : kernel S t x y = kernel S t y x :=
  ClosedFormHeatKernel.realKernel_symm μ evaluation (lift S) t x y

theorem nonnegative_kernel (t : ℝ) (ht : 0 < t) (x y : Space) : 0 ≤ kernel S t x y :=
  ClosedFormHeatKernel.realKernel_nonneg μ j evaluation continuous_evaluation evaluation_ae
    S.operator (lift S) (comp_lift S) S.symmetric S.add S.positive t ht x y

theorem operator_ae (t : ℝ) (ht : 0 < t) (f : H) :
    (S.operator t.toNNReal f : Space → ℝ) =ᵐ[μ] fun x ↦ ∫ y, kernel S t x y * f y ∂μ :=
  ClosedFormHeatKernel.realKernel_operator_ae μ j evaluation continuous_evaluation evaluation_ae
    S.operator (lift S) (comp_lift S) S.symmetric S.add t ht f

theorem chapman_kolmogorov (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x y : Space) :
    Integrable (fun z ↦ kernel S s x z * kernel S t z y) μ ∧
      (∫ z, kernel S s x z * kernel S t z y ∂μ) = kernel S (s+t) x y :=
  ClosedFormHeatKernel.realKernel_chapman_kolmogorov μ j evaluation continuous_evaluation evaluation_ae
    S.operator (lift S) (comp_lift S) S.symmetric S.add s t hs ht x y

/-- The quantitative bound on the real kernel at every radius, before optimizing. -/
theorem kernel_radius_bound (t r : ℝ) (ht : 0 < t) (hr : 0 < r) (x y : Space) :
    |kernel S t x y| ≤
      (1 / Real.sqrt ((μ).real (B x r)) + coefficient r / Real.sqrt t) *
      (1 / Real.sqrt ((μ).real (B y r)) + coefficient r / Real.sqrt t) :=
  AssociatedHeatKernel.kernel_abs_le μ j GasketEnergyHilbert.inclusion_injective
    S.operator S.continuous_orbit S.contraction S.symmetric S.add S.zero S.associated
    linearEval linearEval_ae (fun z ↦ B z 1) (fun _ ↦ coefficient 1)
    (fun z ↦ ball_measurable z 1) (fun z ↦ ball_pos z 1 zero_lt_one)
    (fun z ↦ ball_finite z 1 zero_lt_one) oscillation_unit_norm
    t ht x y (fun z ↦ B z r) (fun z ↦ ball_measurable z r)
    (fun z ↦ ball_pos z r hr) (fun z ↦ ball_finite z r hr)
    (fun _ ↦ coefficient r) (fun _ ↦ coefficient_nonneg r hr.le)
    (oscillation_energy r hr)

private theorem radius_terms (c t : ℝ) (hc : 0 < c) (ht : 0 < t) :
    let r := t^(1/walk)
    let q := -(hausdorff/walk)/2
    1 / Real.sqrt (c*r^hausdorff) = (1 / Real.sqrt c)*t^q ∧
      coefficient r / Real.sqrt t = resistanceConstant*t^q := by
  dsimp only
  have ht₀ : 0 ≤ t := ht.le
  have hr₀ : 0 ≤ t^(1/walk) := Real.rpow_nonneg ht₀ _
  have hw : walk ≠ 0 := positive_walk.ne'
  constructor
  · rw [Real.sqrt_mul hc.le, Real.sqrt_eq_rpow ((t^(1/walk))^hausdorff),
      ← Real.rpow_mul hr₀, ← Real.rpow_mul ht₀]
    have hq : -(hausdorff/walk)/2 = -(1/walk*(hausdorff*(1/2))) := by ring
    rw [hq, Real.rpow_neg ht₀]
    simp only [one_div, mul_inv]
  · rw [coefficient, exponent_eq, Real.sqrt_eq_rpow t, ← Real.rpow_mul ht₀,
      mul_div_assoc, ← Real.rpow_sub ht]
    congr 2
    field_simp [hw]
    ring

/-- Uniform power-law upper prefactor on the actual kernel. -/
theorem uniform_abs_bound : ∃ C : ℝ, 0 < C ∧ ∀ t > 0, ∀ x y : Space,
    |kernel S t x y| ≤ C*t^(-hausdorff/walk) := by
  obtain ⟨c,Cμ,hc,_,hV⟩ := GasketBallVolume.ahlfors
  let A := 1 / Real.sqrt c + resistanceConstant
  have hA : 0 < A := add_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hc)) resistanceConstant_pos
  refine ⟨A^2,by positivity,?_⟩
  intro t ht x y
  let r := t^(1/walk)
  let q := -(hausdorff/walk)/2
  have hr : 0 < r := Real.rpow_pos_of_pos ht _
  have hμ (z : Space) : c*r^hausdorff ≤ (μ).real (B z r) := by
    have h := ENNReal.toReal_mono (ball_finite z r hr) (hV z r hr).1
    rwa [ENNReal.toReal_ofReal (mul_nonneg hc.le (Real.rpow_nonneg hr.le _))] at h
  obtain ⟨h₁,h₂⟩ := radius_terms c t hc ht
  have hendpoint (z : Space) : 1 / Real.sqrt ((μ).real (B z r)) + coefficient r / Real.sqrt t ≤
      A * t^q := by
    have h₀ := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (mul_pos hc (Real.rpow_pos_of_pos hr _)))
      (Real.sqrt_le_sqrt (hμ z))
    calc
      _ ≤ 1 / Real.sqrt (c*r^hausdorff) + coefficient r / Real.sqrt t := add_le_add h₀ le_rfl
      _ = _ := by rw [h₁,h₂]; unfold A q; ring
  have he0 (z : Space) : 0 ≤ 1 / Real.sqrt ((μ).real (B z r)) + coefficient r / Real.sqrt t :=
    add_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _))
      (div_nonneg (coefficient_nonneg _ hr.le) (Real.sqrt_nonneg _))
  calc
    _ ≤ _ := kernel_radius_bound S t r ht hr x y
    _ ≤ (A*t^q)*(A*t^q) :=
      mul_le_mul (hendpoint x) (hendpoint y) (he0 y) (mul_nonneg hA.le (Real.rpow_nonneg ht.le _))
    _ = _ := by
      rw [show (A*t^q)*(A*t^q) = A^2*(t^q*t^q) by ring, ← Real.rpow_add ht]
      congr 2
      unfold q
      ring

theorem uniform_upper_bound : ∃ C : ℝ, 0 < C ∧ ∀ t > 0, ∀ x y : Space,
    kernel S t x y ≤ C*t^(-hausdorff/walk) := by
  obtain ⟨C,hC,h⟩ := uniform_abs_bound S
  exact ⟨C,hC,fun t ht x y ↦ (le_abs_self _).trans (h t ht x y)⟩

end BCCK.GasketHeatKernel
