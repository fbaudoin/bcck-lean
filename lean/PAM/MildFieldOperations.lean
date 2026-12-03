module

public import PAM.MildSolution
public import PAM.BoundedHeatContinuity

/-!
# Linear operations on actual predictable scalar fields

All operations retain the physical scalar representatives. Second-moment
bounds are derived from the original finite-horizon bounds.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Topology

noncomputable section

namespace PAM.MildSolution

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

namespace Field

variable {N}

/-- The L² section norm is the actual scalar second moment. -/
theorem norm_sectionLp_sq (u : Field N) (t : ℝ≥0) (x : V) :
    ‖u.sectionLp t x‖ ^ 2 = ∫ ω, (u.value t x ω) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2Pairing.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [u.sectionLp_ae_eq t x] with ω hω
  simp only [hω, pow_two]

/-- Zero is an actual predictable scalar field. -/
def zero : Field N where
  value _ _ _ := 0
  predictable _ := stronglyMeasurable_const
  sectionL2 _ _ := MemLp.zero
  momentBound _ := ⟨0, le_refl _, by simp⟩

/-- Addition preserves the original scalar field class. -/
def add (u v : Field N) : Field N where
  value t x ω := u.value t x ω + v.value t x ω
  predictable x := (u.predictable x).add (v.predictable x)
  sectionL2 t x := (u.sectionL2 t x).add (v.sectionL2 t x)
  momentBound T := by
    obtain ⟨M, hM, hu⟩ := u.momentBound T
    obtain ⟨K, hK, hv⟩ := v.momentBound T
    refine ⟨2 * (M + K), by positivity, ?_⟩
    intro t ht x
    calc
      _ ≤ ∫ ω, 2 * (u.value t x ω) ^ 2 + 2 * (v.value t x ω) ^ 2 ∂μ := by
        apply integral_mono ((u.sectionL2 t x).add (v.sectionL2 t x)).integrable_sq
          (((u.sectionL2 t x).integrable_sq.const_mul 2).add
            ((v.sectionL2 t x).integrable_sq.const_mul 2))
        intro ω
        change (u.value t x ω + v.value t x ω) ^ 2 ≤ _
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (u.value t x ω - v.value t x ω)]
      _ = 2 * (∫ ω, (u.value t x ω) ^ 2 ∂μ) +
          2 * (∫ ω, (v.value t x ω) ^ 2 ∂μ) := by
        rw [integral_add ((u.sectionL2 t x).integrable_sq.const_mul 2)
          ((v.sectionL2 t x).integrable_sq.const_mul 2), integral_const_mul,
          integral_const_mul]
      _ ≤ _ := by linarith [hu t ht x, hv t ht x]

/-- Subtraction preserves the original scalar field class. -/
def sub (u v : Field N) : Field N where
  value t x ω := u.value t x ω - v.value t x ω
  predictable x := (u.predictable x).sub (v.predictable x)
  sectionL2 t x := (u.sectionL2 t x).sub (v.sectionL2 t x)
  momentBound T := by
    obtain ⟨M, hM, hu⟩ := u.momentBound T
    obtain ⟨K, hK, hv⟩ := v.momentBound T
    refine ⟨2 * (M + K), by positivity, ?_⟩
    intro t ht x
    calc
      _ ≤ ∫ ω, 2 * (u.value t x ω) ^ 2 + 2 * (v.value t x ω) ^ 2 ∂μ := by
        apply integral_mono ((u.sectionL2 t x).sub (v.sectionL2 t x)).integrable_sq
          (((u.sectionL2 t x).integrable_sq.const_mul 2).add
            ((v.sectionL2 t x).integrable_sq.const_mul 2))
        intro ω
        change (u.value t x ω - v.value t x ω) ^ 2 ≤ _
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (u.value t x ω + v.value t x ω)]
      _ = 2 * (∫ ω, (u.value t x ω) ^ 2 ∂μ) +
          2 * (∫ ω, (v.value t x ω) ^ 2 ∂μ) := by
        rw [integral_add ((u.sectionL2 t x).integrable_sq.const_mul 2)
          ((v.sectionL2 t x).integrable_sq.const_mul 2), integral_const_mul,
          integral_const_mul]
      _ ≤ _ := by linarith [hu t ht x, hv t ht x]

/-- Addition of scalar representatives agrees with addition of the actual L² sections. -/
theorem sectionLp_add (u v : Field N) (t : ℝ≥0) (x : V) :
    (u.add v).sectionLp t x = u.sectionLp t x + v.sectionLp t x := by
  apply Lp.ext
  filter_upwards [(u.add v).sectionLp_ae_eq t x, u.sectionLp_ae_eq t x,
    v.sectionLp_ae_eq t x, Lp.coeFn_add (u.sectionLp t x) (v.sectionLp t x)]
    with ω ha hu hv hsum
  rw [hsum, Pi.add_apply, hu, hv, ha]
  rfl

/-- Subtraction of scalar representatives agrees with subtraction of actual L² sections. -/
theorem sectionLp_sub (u v : Field N) (t : ℝ≥0) (x : V) :
    (u.sub v).sectionLp t x = u.sectionLp t x - v.sectionLp t x := by
  apply Lp.ext
  filter_upwards [(u.sub v).sectionLp_ae_eq t x, u.sectionLp_ae_eq t x,
    v.sectionLp_ae_eq t x, Lp.coeFn_sub (u.sectionLp t x) (v.sectionLp t x)]
    with ω ha hu hv hsum
  rw [hsum, Pi.sub_apply, hu, hv, ha]
  rfl

/-- The actual local spatial integrand for one physical heat component. -/
def heatIntegrand (u : Field N) (β : ℝ) (t : ℝ≥0) (x y : V) :
    LocalStochasticIntegral.Target G N :=
  SingleSiteStochasticIntegral.field G N
    (fun s ω ↦ SingleSiteStochasticIntegral.heatMultiplier G β t x y s * u.value s y ω)
    (SingleSiteStochasticIntegral.stronglyPredictable_heatCoefficient G N
      (fun s ω ↦ u.value s y ω) (u.predictable y) β t x y)
    (SingleSiteStochasticIntegral.memLp_heatCoefficient G N
      (fun s ω ↦ u.value s y ω) (u.predictable y) (u.localL2 y) β t x y) y

/-- The local integrand retains the original scalar coefficient product almost everywhere. -/
theorem heatIntegrand_ae_eq (u : Field N) (β : ℝ) (t : ℝ≥0) (x y : V) :
    (u.heatIntegrand G β t x y).val =ᵐ[HilbertStepEnergy.timeMeasure.prod μ]
      (fun p : ℝ≥0 × Ω ↦
        (SingleSiteStochasticIntegral.heatMultiplier G β t x y p.1 * u.value p.1 y p.2) •
          CoordinateNoiseIntegral.vector G N y) :=
  SingleSiteStochasticIntegral.field_ae_eq G N _ _ _ y

/-- Physical subtraction descends through the original covariance-null quotient. -/
theorem heatIntegrand_sub (u v : Field N) (β : ℝ) (t : ℝ≥0) (x y : V) :
    (u.sub v).heatIntegrand G β t x y =
      u.heatIntegrand G β t x y - v.heatIntegrand G β t x y := by
  apply LocallyPredictableLp.ext_ae
  filter_upwards [(u.sub v).heatIntegrand_ae_eq G β t x y,
    u.heatIntegrand_ae_eq G β t x y, v.heatIntegrand_ae_eq G β t x y,
    AEEqFun.coeFn_sub (u.heatIntegrand G β t x y).val
      (v.heatIntegrand G β t x y).val] with p hs hu hv hsub
  change ((u.sub v).heatIntegrand G β t x y).val p =
    ((u.heatIntegrand G β t x y).val - (v.heatIntegrand G β t x y).val) p
  rw [hsub, Pi.sub_apply, hs, hu, hv]
  simp only [sub, mul_sub, sub_smul]

/-- Physical addition descends through the original covariance-null quotient. -/
theorem heatIntegrand_add (u v : Field N) (β : ℝ) (t : ℝ≥0) (x y : V) :
    (u.add v).heatIntegrand G β t x y =
      u.heatIntegrand G β t x y + v.heatIntegrand G β t x y := by
  apply LocallyPredictableLp.ext_ae
  filter_upwards [(u.add v).heatIntegrand_ae_eq G β t x y,
    u.heatIntegrand_ae_eq G β t x y, v.heatIntegrand_ae_eq G β t x y,
    AEEqFun.coeFn_add (u.heatIntegrand G β t x y).val
      (v.heatIntegrand G β t x y).val] with p hs hu hv hadd
  change ((u.add v).heatIntegrand G β t x y).val p =
    ((u.heatIntegrand G β t x y).val + (v.heatIntegrand G β t x y).val) p
  rw [hadd, Pi.add_apply, hs, hu, hv]
  simp only [add, mul_add, add_smul]

/-- The zero physical field represents zero in every local heat integrand. -/
theorem heatIntegrand_zero (β : ℝ) (t : ℝ≥0) (x y : V) :
    (zero (N := N)).heatIntegrand G β t x y = 0 := by
  apply LocallyPredictableLp.ext_ae
  filter_upwards [(zero (N := N)).heatIntegrand_ae_eq G β t x y,
    AEEqFun.coeFn_zero (μ := HilbertStepEnergy.timeMeasure.prod μ)
      (β := SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N))]
    with p hp hz
  change ((zero (N := N)).heatIntegrand G β t x y).val p =
    (0 : AEEqFun (ℝ≥0 × Ω) _ (HilbertStepEnergy.timeMeasure.prod μ)) p
  rw [hp, hz]
  simp only [zero, mul_zero, zero_smul, Pi.zero_apply]

/-- The constructed single-site heat integral is linear under physical subtraction. -/
theorem component_sub (u v : Field N) (β : ℝ) (t : ℝ≥0) (x y : V) :
    (u.sub v).component G β t x y = u.component G β t x y - v.component G β t x y := by
  change LocalStochasticIntegral.atTime G N t ((u.sub v).heatIntegrand G β t x y) =
    LocalStochasticIntegral.atTime G N t (u.heatIntegrand G β t x y) -
      LocalStochasticIntegral.atTime G N t (v.heatIntegrand G β t x y)
  rw [heatIntegrand_sub, map_sub]

/-- Actual single-site heat integration preserves addition of physical fields. -/
theorem component_add (u v : Field N) (β : ℝ) (t : ℝ≥0) (x y : V) :
    (u.add v).component G β t x y = u.component G β t x y + v.component G β t x y := by
  change LocalStochasticIntegral.atTime G N t ((u.add v).heatIntegrand G β t x y) =
    LocalStochasticIntegral.atTime G N t (u.heatIntegrand G β t x y) +
      LocalStochasticIntegral.atTime G N t (v.heatIntegrand G β t x y)
  rw [heatIntegrand_add, map_add]

/-- Every actual heat component of the zero physical field is zero. -/
theorem component_zero (β : ℝ) (t : ℝ≥0) (x y : V) :
    (zero (N := N)).component G β t x y = 0 := by
  change LocalStochasticIntegral.atTime G N t ((zero (N := N)).heatIntegrand G β t x y) = 0
  rw [heatIntegrand_zero, map_zero]

/-- The zero physical field has zero L² sections. -/
theorem sectionLp_zero (t : ℝ≥0) (x : V) : (zero (N := N)).sectionLp t x = 0 := by
  apply Lp.ext
  exact ((zero (N := N)).sectionLp_ae_eq t x).trans (Lp.coeFn_zero ℝ 2 μ).symm

end Field

/-- The deterministic physical heat evolution is an actual predictable field. -/
def heatField (f : G.Bounded) : Field N where
  value t x _ := (G.boundedHeatOperator t f x).re
  predictable x := by
    apply PredictableScalarMultiplier.stronglyPredictable_time
    exact Complex.continuous_re.comp
      ((lp.evalCLM ℂ (fun _ : V ↦ ℂ) ∞ x).continuous.comp
        (G.continuous_boundedHeatOperator_apply f))
  sectionL2 _ _ := by
    have := N.gaussian.isProbabilityMeasure
    exact memLp_const _
  momentBound T := by
    have := N.gaussian.isProbabilityMeasure
    refine ⟨‖f‖ ^ 2, sq_nonneg _, ?_⟩
    intro t _ x
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    calc
      _ = |(G.boundedHeatOperator t f x).re| ^ 2 := (sq_abs _).symm
      _ ≤ ‖f‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _)
        ((Complex.abs_re_le_norm _).trans
          (G.norm_boundedHeatOperator_apply_apply_le t f x)) 2

/-- The deterministic field's L² section is exactly the original mild heat term. -/
theorem heatField_sectionLp (f : G.Bounded) (t : ℝ≥0) (x : V) :
    (heatField G N f).sectionLp t x = heatTerm G N f t x := by
  apply Lp.ext
  exact ((heatField G N f).sectionLp_ae_eq t x).trans (heatTerm_ae_eq G N f t x).symm

end PAM.MildSolution
