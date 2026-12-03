module
public import BCCK.GasketHeatKernel
public import BCCK.ClosedFormHeatDifference

/-! # Cutoff tests and resistance estimates for the original gasket heat kernel -/

@[expose] public section
open MeasureTheory Set
open scoped NNReal ENNReal InnerProductSpace BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketHeatLocalLower
open GasketDilationSpace GasketNormalizedMeasure GasketHeatEvaluation GasketHeatKernel

local notation "μ" => normalized
local notation "D" => GasketEnergyHilbert.Domain
local notation "j" => GasketEnergyHilbert.inclusion
local notation "E" => ClosedFormAssociation.energy j
local notation "B" => GasketBallVolume.ball

variable (S : Semigroup)

/-- Actual form evaluation changes by a controlled amount during positive-time evolution. -/
theorem pointwise_difference_le (t : ℝ≥0) (ht : 0 < t) (u : D) (x : Space)
    (r : ℝ) (hr : 0 < r) :
    |evaluation x (lift S t ht (j u)) - evaluation x u| ≤
      (Real.sqrt (2 * (t : ℝ)) / Real.sqrt ((μ).real (B x r)) + 2 * coefficient r) *
        Real.sqrt (E u u) := by
  let v := lift S t ht (j u)
  have ha : |evaluation x (v-u)| ≤ ‖j (v-u)‖ / Real.sqrt ((μ).real (B x r)) +
      coefficient r * Real.sqrt (E (v-u) (v-u)) :=
    ClosedFormEvaluation.bound_on_set μ j (fun x ↦ (evaluation x).toLinearMap) evaluation_ae
      x (v-u) (B x r) (ball_measurable x r) (ball_pos x r hr) (ball_finite x r hr) _
      (fun y hy ↦ oscillation_energy r hr x y hy _)
  have hju : j (v-u) = S.operator t (j u)-j u := by
    rw [map_sub]
    exact congrArg (· - j u) (DFunLike.congr_fun (comp_lift S t ht) (j u))
  have hnorm : ‖j (v-u)‖ ≤ Real.sqrt (2 * (t : ℝ)) * Real.sqrt (E u u) := by
    rw [hju, ← Real.sqrt_mul (by positivity : 0 ≤ 2 * (t:ℝ))]
    rw [← Real.sqrt_sq (norm_nonneg (S.operator t (j u)-j u))]
    exact Real.sqrt_le_sqrt (ClosedFormHeatDifference.square_norm_difference_le
      S.operator S.continuous_orbit S.contraction S.symmetric S.add S.zero
      j GasketEnergyHilbert.inclusion_injective S.associated t ht u)
  have hv : E v v ≤ E u u :=
    ClosedFormHeatDifference.lift_energy_le
      S.operator S.continuous_orbit S.contraction S.symmetric S.add S.zero
      j GasketEnergyHilbert.inclusion_injective S.associated t ht u
  have he : E (v-u) (v-u) ≤ 4 * E u u := by
    have hh := ClosedFormHeatDifference.energy_sub_le j GasketRegularDirichletForm.nonnegative v u
    linarith
  have hes : Real.sqrt (E (v-u) (v-u)) ≤ 2 * Real.sqrt (E u u) := by
    have hh := Real.sqrt_le_sqrt he
    simpa only [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] using hh
  have hw := add_le_add
    (div_le_div_of_nonneg_right hnorm (Real.sqrt_nonneg ((μ).real (B x r))))
    (mul_le_mul_of_nonneg_left hes (coefficient_nonneg r hr.le))
  have halg :
      Real.sqrt (2 * (t:ℝ)) * Real.sqrt (E u u) / Real.sqrt ((μ).real (B x r)) +
        coefficient r * (2 * Real.sqrt (E u u)) =
      (Real.sqrt (2 * (t:ℝ)) / Real.sqrt ((μ).real (B x r)) + 2 * coefficient r) *
        Real.sqrt (E u u) := by rw [add_mul, div_mul_eq_mul_div₀]; ring
  rw [halg] at hw
  simpa only [map_sub, v] using ha.trans hw

private theorem positive_time_congr {A : Type*} (F : ∀ t : ℝ≥0, 0 < t → A)
    (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t) (h : s = t) : F s hs = F t ht := by
  subst t
  rfl

/-- The literal kernel at twice the time pairs the two half-time Riesz rows. -/
theorem double_time_inner (t : ℝ≥0) (ht : 0 < t) (x y : Space) :
    kernel S (2 * (t : ℝ)) x y =
      inner ℝ (ClosedFormHeatKernel.row μ evaluation (lift S) t ht x)
        (ClosedFormHeatKernel.row μ evaluation (lift S) t ht y) := by
  have h2 : 0 < 2 * (t:ℝ) := by positivity
  rw [GasketHeatKernel.kernel, ClosedFormHeatKernel.realKernel_pos μ evaluation (lift S) h2]
  have he : (2 * (t:ℝ)).toNNReal / 2 = t := by
    apply NNReal.eq
    rw [NNReal.coe_div, Real.coe_toNNReal _ h2.le, NNReal.coe_ofNat]
    ring
  have h2n : 0 < (2 * (t:ℝ)).toNNReal := Real.toNNReal_pos.mpr h2
  simp only [ClosedFormHeatKernel.kernel, dite_eq_left h2n]
  let pair (s : ℝ≥0) (hs : 0 < s) :=
    inner ℝ (ClosedFormHeatKernel.row μ evaluation (lift S) s hs x)
      (ClosedFormHeatKernel.row μ evaluation (lift S) s hs y)
  have hp : 0 < (2 * (t:ℝ)).toNNReal / 2 := div_pos h2n (by norm_num)
  change pair ((2 * (t:ℝ)).toNNReal / 2) hp = pair t ht
  exact positive_time_congr pair _ t hp ht he

/-- The literal kernel diagonal is the square of its Riesz row norm at half time. -/
theorem diagonal_row_norm_sq (t : ℝ≥0) (ht : 0 < t) (x : Space) :
    kernel S (2 * (t : ℝ)) x x =
      ‖ClosedFormHeatKernel.row μ evaluation (lift S) t ht x‖^2 := by
  rw [double_time_inner S t ht,real_inner_self_eq_norm_sq]

/-- A finite-energy test taking value one gives a diagonal lower bound at twice the test time. -/
theorem diagonal_from_test (t : ℝ≥0) (ht : 0 < t) (x : Space) (u : D)
    (r : ℝ) (hr : 0 < r) (hx : evaluation x u = 1)
    (hsmall : (Real.sqrt (2 * (t : ℝ)) / Real.sqrt ((μ).real (B x r)) + 2 * coefficient r) *
        Real.sqrt (E u u) ≤ 1/2) :
    1/4 ≤ kernel S (2 * (t : ℝ)) x x * ‖j u‖^2 := by
  have hdiff := (pointwise_difference_le S t ht u x r hr).trans hsmall
  rw [hx] at hdiff
  have hl : 1/2 ≤ evaluation x (lift S t ht (j u)) := by
    linarith [(abs_le.mp hdiff).1]
  rw [← ClosedFormHeatKernel.inner_row μ evaluation (lift S) t ht x (j u)] at hl
  have hs := hl.trans (real_inner_le_norm (ClosedFormHeatKernel.row μ evaluation (lift S) t ht x) (j u))
  have hh := (sq_le_sq₀ (by norm_num) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hs
  rw [mul_pow, ← diagonal_row_norm_sq S t ht x] at hh
  nlinarith

/-- Heat-kernel oscillation in one spatial coordinate, with its own diagonal as the energy source. -/
theorem kernel_oscillation_at_double_time (t : ℝ≥0) (ht : 0 < t) (x y : Space)
    (r : ℝ) (hr : 0 < r) (hy : y ∈ B x r) :
    |kernel S (2 * (t:ℝ)) x x - kernel S (2 * (t:ℝ)) x y| ≤
      coefficient r * Real.sqrt (kernel S (2 * (t:ℝ)) x x / (2 * (t:ℝ))) := by
  let f := ClosedFormHeatKernel.row μ evaluation (lift S) t ht x
  let u := lift S t ht f
  have hrow (z : Space) : kernel S (2 * (t:ℝ)) x z = evaluation z u := by
    rw [double_time_inner S t ht,real_inner_comm,ClosedFormHeatKernel.inner_row]
  rw [hrow x,hrow y]
  apply (oscillation_energy r hr x y hy u).trans
  apply mul_le_mul_of_nonneg_left _ (coefficient_nonneg r hr.le)
  apply Real.sqrt_le_sqrt
  have hbound := ClosedFormHeatSmoothing.energy_lift_le S.operator S.continuous_orbit
    S.contraction S.symmetric S.add S.zero j GasketEnergyHilbert.inclusion_injective
    S.associated t ht f
  rw [← hrow x,diagonal_row_norm_sq S t ht x]
  exact hbound

/-- The exact near-diagonal implication at a radius whose resistance error fits the diagonal. -/
theorem half_diagonal_of_radius (t : ℝ≥0) (ht : 0 < t) (x y : Space)
    (r : ℝ) (hr : 0 < r) (hy : y ∈ B x r)
    (hsmall : (coefficient r)^2 ≤ (t:ℝ) * kernel S (2 * (t:ℝ)) x x / 2) :
    kernel S (2 * (t:ℝ)) x x / 2 ≤ kernel S (2 * (t:ℝ)) x y := by
  let p := kernel S (2 * (t:ℝ)) x x
  have hp : 0 ≤ p := by
    change 0 ≤ kernel S (2 * (t:ℝ)) x x
    rw [diagonal_row_norm_sq S t ht x]
    positivity
  have ht0 : (0:ℝ) < t := ht
  have hd : 0 < 2 * (t:ℝ) := by positivity
  have hpos : 0 ≤ Real.sqrt (p / (2 * (t:ℝ))) := Real.sqrt_nonneg _
  have hs : coefficient r * Real.sqrt (p / (2 * (t:ℝ))) ≤ p / 2 := by
    apply (sq_le_sq₀ (mul_nonneg (coefficient_nonneg r hr.le) hpos) (div_nonneg hp (by norm_num))).mp
    rw [mul_pow,Real.sq_sqrt (div_nonneg hp hd.le)]
    calc
      _ ≤ ((t:ℝ)*p/2) * (p/(2*(t:ℝ))) :=
        mul_le_mul_of_nonneg_right hsmall (div_nonneg hp hd.le)
      _ = _ := by field_simp
  have hu := (kernel_oscillation_at_double_time S t ht x y r hr hy).trans hs
  linarith [(abs_le.mp hu).2]

end BCCK.GasketHeatLocalLower
