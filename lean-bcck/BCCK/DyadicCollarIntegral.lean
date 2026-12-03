module

public import BCCK.DenseCollarGridLimit
public import BCCK.BorelKilledExpectation

/-! # DyadicCollarIntegral

Two actual dominated-convergence passages under the unchanged raw law transfer
finite dyadic collar products first to their true inner limit and then to the
literal strict-survival terminal observable. Every finite and inner integral is
genuinely integrable. The proved original completion transfer identifies the
outer limit with the actual path-killed measure. Only AE continuous paths are
used; completeness of the raw law is never assumed.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical BoundedContinuousFunction
noncomputable section
namespace BCCK.DyadicCollarIntegral
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Ω] (B : ℝ≥0 → Ω → X) (hB : ∀ u, Measurable (B u))
  (z : X) (R : ℝ) (h : ℝ≥0) (hh : 0 < h)

local notation "G" => DyadicCollarGrid.grid h

def finiteValue (g : X →ᵇ ℝ) (m n : ℕ) (ω : Ω) : ℝ :=
  BallSurvivalCutoff.value z R m (B 0 ω) *
    (DenseCollarGridLimit.product G (fun u ↦ B u ω) z R m n).toReal * g (B h ω)

def innerValue (g : X →ᵇ ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  BallSurvivalCutoff.value z R m (B 0 ω) *
    (DenseCollarGridLimit.inner G (fun u ↦ B u ω) z R m).toReal * g (B h ω)

include hB in
theorem measurable_finiteValue (g : X →ᵇ ℝ) (m n : ℕ) : Measurable (finiteValue B z R h g m n) := by
  have hp : Measurable (fun ω ↦ DenseCollarGridLimit.product G (fun u ↦ B u ω) z R m n) := by
    unfold DenseCollarGridLimit.product
    exact Finset.measurable_prod _ (fun u _ ↦
      ((BallSurvivalCutoff.continuous z R m).measurable.comp (hB u)).ennreal_ofReal)
  exact (((BallSurvivalCutoff.continuous z R m).measurable.comp (hB 0)).mul
    (ENNReal.measurable_toReal.comp hp)).mul (g.continuous.measurable.comp (hB h))

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Ω] in
theorem tendsto_finiteValue (g : X →ᵇ ℝ) (m : ℕ) (ω : Ω) :
    Tendsto (fun n ↦ finiteValue B z R h g m n ω) atTop (𝓝 (innerValue B z R h g m ω)) :=
  (tendsto_const_nhds.mul (DenseCollarGridLimit.tendsto_real_product G
    (DyadicCollarGrid.monotone h) (fun u ↦ B u ω) z R m)).mul tendsto_const_nhds

include hB in
theorem measurable_innerValue (g : X →ᵇ ℝ) (m : ℕ) : Measurable (innerValue B z R h g m) :=
  measurable_of_tendsto_metrizable (measurable_finiteValue B hB z R h g m)
    (tendsto_pi_nhds.mpr (tendsto_finiteValue B z R h g m))

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Ω] in
theorem norm_of_weight (g : X →ᵇ ℝ) (m : ℕ) (ω : Ω) (a : ℝ≥0∞) (ha : a ≤ 1) :
    ‖BallSurvivalCutoff.value z R m (B 0 ω) * a.toReal * g (B h ω)‖ ≤ ‖g‖ := by
  have hreal : a.toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) ha
  have hw : 0 ≤ BallSurvivalCutoff.value z R m (B 0 ω) * a.toReal :=
    mul_nonneg (BallSurvivalCutoff.nonneg z R m _) ENNReal.toReal_nonneg
  have hw' : BallSurvivalCutoff.value z R m (B 0 ω) * a.toReal ≤ 1 := by
    calc
      _ ≤ 1 * 1 := mul_le_mul (BallSurvivalCutoff.le_one z R m _) hreal
        ENNReal.toReal_nonneg zero_le_one
      _ = 1 := one_mul _
  rw [norm_mul, Real.norm_of_nonneg hw]
  exact (mul_le_mul hw' (g.norm_coe_le_norm _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Ω] in
theorem norm_finiteValue_le (g : X →ᵇ ℝ) (m n : ℕ) (ω : Ω) :
    ‖finiteValue B z R h g m n ω‖ ≤ ‖g‖ :=
  norm_of_weight B z R h g m ω _ (DenseCollarGridLimit.product_le_one G _ z R m n)

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Ω] in
theorem norm_innerValue_le (g : X →ᵇ ℝ) (m : ℕ) (ω : Ω) :
    ‖innerValue B z R h g m ω‖ ≤ ‖g‖ :=
  norm_of_weight B z R h g m ω _ (DenseCollarGridLimit.inner_le_one G _ z R m)

variable (Q : Measure Ω) [IsFiniteMeasure Q]

include hB in
theorem integrable_finiteValue (g : X →ᵇ ℝ) (m n : ℕ) :
    Integrable (finiteValue B z R h g m n) Q :=
  Integrable.of_bound (measurable_finiteValue B hB z R h g m n).aestronglyMeasurable ‖g‖
    (Eventually.of_forall (norm_finiteValue_le B z R h g m n))

include hB in
theorem integrable_innerValue (g : X →ᵇ ℝ) (m : ℕ) :
    Integrable (innerValue B z R h g m) Q :=
  Integrable.of_bound (measurable_innerValue B hB z R h g m).aestronglyMeasurable ‖g‖
    (Eventually.of_forall (norm_innerValue_le B z R h g m))

include hB in
theorem tendsto_inner_integral (g : X →ᵇ ℝ) (m : ℕ) :
    Tendsto (fun n ↦ ∫ ω, finiteValue B z R h g m n ω ∂Q) atTop
      (𝓝 (∫ ω, innerValue B z R h g m ω ∂Q)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖)
  · intro n
    exact (measurable_finiteValue B hB z R h g m n).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Eventually.of_forall (norm_finiteValue_le B z R h g m n)
  · exact Eventually.of_forall (tendsto_finiteValue B z R h g m)

include hB hh in
/-- The second actual DCT recovers the literal strict-survival terminal observable under the raw law. -/
theorem tendsto_target_integral (hc : ∀ᵐ ω ∂Q, Continuous (fun u : ℝ≥0 ↦ B u ω))
    (g : X →ᵇ ℝ) :
    Tendsto (fun m ↦ ∫ ω, innerValue B z R h g m ω ∂Q) atTop
      (𝓝 (∫ ω, BorelSurvivalIntegral.target B z R h 0 (g : X → ℝ) ω ∂Q)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖)
  · intro m
    exact (measurable_innerValue B hB z R h g m).aestronglyMeasurable
  · exact integrable_const _
  · intro m
    exact Eventually.of_forall (norm_innerValue_le B z R h g m)
  · filter_upwards [hc] with ω hω
    have he := (DenseCollarGridLimit.tendsto_dyadic_survival (fun u ↦ B u ω) hω z R h hh).mul
      (tendsto_const_nhds (x := g (B h ω)))
    convert he using 1
    · rfl
    · congr 1
      simp only [BorelSurvivalIntegral.target, zero_add]
      split_ifs <;> simp

variable [IsProbabilityMeasure Q]

include hB hh in
omit [IsFiniteMeasure Q] in
/-- The two proved collar limits give the actual original completed-law killed integral. -/
theorem tendsto_killed_integral (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (hadapt : Adapted ℱ B) (hc : ∀ᵐ ω ∂Q, Continuous (fun u : ℝ≥0 ↦ B u ω))
    (g : X →ᵇ ℝ) :
    Tendsto (fun m ↦ ∫ ω, innerValue B z R h g m ω ∂Q) atTop
      (𝓝 (∫ y, g y ∂BallKilledLaw.law Q B z R h)) := by
  rw [← BorelKilledExpectation.integral_target Q ℱ B hadapt hc z R h hh
    g g.continuous.measurable ‖g‖ (norm_nonneg _) g.norm_coe_le_norm]
  exact tendsto_target_integral B hB z R h hh Q hc g

end BCCK.DyadicCollarIntegral
