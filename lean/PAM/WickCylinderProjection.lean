module

public import PAM.GaussianFiniteProjection
public import PAM.GaussianWickSeries
public import PAM.L2BochnerIntegral
public import PAM.ProductAverage

/-! # Finite Gaussian cylinders and actual Hilbert-valued averaging

The L² conditional projection commutes with genuine Bochner averages of Wick
exponentials. Uniformly bounded deterministic Hilbert directions supply all
integrability assumptions. The literal finite-coordinate formula is obtained
before averaging, including covariance-null directions.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace PAM.WickCylinderProjection

variable {Ω H ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (W : H →ₗᵢ[ℝ] Lp ℝ 2 μ)
  (hLaw : ∀ h : H, HasLaw (W h : Ω → ℝ)
    (gaussianReal 0 (‖h‖ ^ 2).toNNReal) μ)
include hLaw

/-- Every actual abstract Hilbert exponential is square integrable. -/
theorem memLp_hilbert (h : H) :
    MemLp (GaussianWickExponential.hilbert W h) 2 μ := by
  rw [GaussianWickExponential.hilbert_eq_scalar]
  exact GaussianWickSeries.memLp_scalar (hLaw h) 1

/-- The genuine L² class of an arbitrary isonormal Wick exponential. -/
def value (h : H) : Lp ℝ 2 μ :=
  (memLp_hilbert W hLaw h).toLp (GaussianWickExponential.hilbert W h)

theorem value_ae (h : H) :
    value W hLaw h =ᵐ[μ] GaussianWickExponential.hilbert W h :=
  MemLp.coeFn_toLp _

theorem inner_value (h k : H) :
    inner ℝ (value W hLaw h) (value W hLaw k) = Real.exp (inner ℝ h k) := by
  rw [L2.inner_def]
  calc
    _ = ∫ ω, GaussianWickExponential.hilbert W h ω *
        GaussianWickExponential.hilbert W k ω ∂μ := by
      apply integral_congr_ae
      filter_upwards [value_ae W hLaw h, value_ae W hLaw k] with ω hh hk
      simp only [Real.inner_apply, hh, hk]
    _ = _ := GaussianWickExponential.integral_hilbert_mul W hLaw h k

theorem norm_value_sq (h : H) : ‖value W hLaw h‖ ^ 2 = Real.exp (‖h‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_value, real_inner_self_eq_norm_sq]

/-- Continuity follows from the actual signed exponential covariance identity. -/
theorem continuous_value : Continuous (value W hLaw) := by
  have he (h k : H) : ‖value W hLaw h - value W hLaw k‖ =
      Real.sqrt (Real.exp (‖h‖ ^ 2) + Real.exp (‖k‖ ^ 2) -
        2 * Real.exp (inner ℝ h k)) := by
    rw [← inner_value W hLaw, ← norm_value_sq W hLaw h, ← norm_value_sq W hLaw k]
    rw [← Real.sqrt_sq (norm_nonneg (value W hLaw h - value W hLaw k))]
    congr 1
    rw [norm_sub_sq_real]
    ring
  apply continuous_iff_continuousAt.mpr
  intro k
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp_rw [he]
  have hc : Continuous (fun h : H ↦ Real.sqrt (Real.exp (‖h‖ ^ 2) +
      Real.exp (‖k‖ ^ 2) - 2 * Real.exp (inner ℝ h k))) := by fun_prop
  have hz : Real.exp (‖k‖ ^ 2) + Real.exp (‖k‖ ^ 2) -
      2 * Real.exp (inner ℝ k k) = 0 := by rw [real_inner_self_eq_norm_sq]; ring
  simpa only [hz, Real.sqrt_zero] using hc.tendsto k

omit W hLaw in
theorem continuous_projection [Fintype ι] (k : ι → H) :
    Continuous (fun h : H ↦ FiniteOrthogonalProjection.projection h k) := by
  unfold FiniteOrthogonalProjection.projection FiniteOrthogonalProjection.coefficient
  exact continuous_finsetSum _ (fun i _ ↦
    ((continuous_id.inner continuous_const).div_const _).smul continuous_const)

/-- The usual conditional expectation, as an actual continuous L² operator. -/
def conditional {m : MeasurableSpace Ω} (hm : m ≤ mΩ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (@lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ).subtypeL.comp (condExpL2 ℝ ℝ hm)

omit W hLaw in
theorem conditional_ae [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) (X : Lp ℝ 2 μ) :
    conditional hm X =ᵐ[μ] μ[(X : Ω → ℝ) | m] := by
  have hc := (Lp.memLp X).condExpL2_ae_eq_condExp (𝕜 := ℝ) hm
  rw [Lp.toLp_coeFn X (Lp.memLp X)] at hc
  exact hc

variable [Fintype ι]
  (hJoint : IsGaussianProcess (fun h : H ↦ (W h : Ω → ℝ)) μ)
include hJoint

/-- The actual L² conditional projection is the Wick exponential
of the finite Hilbert projection. -/
theorem conditional_value (h : H) (k : ι → H)
    (hk : ∀ i j, i ≠ j → inner ℝ (k i) (k j) = 0) :
    conditional (GaussianFiniteProjection.sigma_le W k) (value W hLaw h) =
      value W hLaw (FiniteOrthogonalProjection.projection h k) := by
  have := hJoint.isProbabilityMeasure
  apply Lp.ext
  exact (conditional_ae (GaussianFiniteProjection.sigma_le W k) _).trans
    ((condExp_congr_ae (m := GaussianFiniteProjection.sigma W k) (value_ae W hLaw h)).trans
      ((GaussianFiniteProjection.condExp_hilbert W hLaw hJoint h k hk).trans
        (value_ae W hLaw _).symm))

variable {A : Type*} [MeasurableSpace A] (ν : Measure A)

/-- Genuine Bochner averaging and Gaussian conditioning commute, with no path-law premise. -/
theorem conditional_integral (v : A → H)
    (hv : Integrable (fun a ↦ value W hLaw (v a)) ν) (k : ι → H)
    (hk : ∀ i j, i ≠ j → inner ℝ (k i) (k j) = 0) :
    conditional (GaussianFiniteProjection.sigma_le W k)
      (∫ a, value W hLaw (v a) ∂ν) =
        ∫ a, value W hLaw (FiniteOrthogonalProjection.projection (v a) k) ∂ν := by
  rw [← (conditional (GaussianFiniteProjection.sigma_le W k)).integral_comp_comm hv]
  exact integral_congr_ae (Eventually.of_forall (fun a ↦ conditional_value W hLaw hJoint _ k hk))

omit hJoint [Fintype ι] in
/-- A bounded family of actual deterministic directions gives a genuine integrable L² family. -/
theorem integrable_value [IsFiniteMeasure ν] (v : A → H) (hv : StronglyMeasurable v)
    (R : ℝ) (hR : ∀ a, ‖v a‖ ≤ R) :
    Integrable (fun a ↦ value W hLaw (v a)) ν := by
  apply (integrable_const (Real.sqrt (Real.exp (R ^ 2)))).mono'
    ((continuous_value W hLaw).comp_stronglyMeasurable hv).aestronglyMeasurable
  exact Eventually.of_forall (fun a ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (value W hLaw (v a))), norm_value_sq]
    exact Real.sqrt_le_sqrt (Real.exp_le_exp.mpr
      (pow_le_pow_left₀ (norm_nonneg _) (hR a) 2)))

/-- Bounded-direction path averaging has the exact projected conditional class. -/
theorem conditional_integral_of_bound [IsFiniteMeasure ν] (v : A → H)
    (hv : StronglyMeasurable v) (R : ℝ) (hR : ∀ a, ‖v a‖ ≤ R) (k : ι → H)
    (hk : ∀ i j, i ≠ j → inner ℝ (k i) (k j) = 0) :
    μ[((∫ a, value W hLaw (v a) ∂ν : Lp ℝ 2 μ) : Ω → ℝ) |
      GaussianFiniteProjection.sigma W k] =ᵐ[μ]
        ((∫ a, value W hLaw (FiniteOrthogonalProjection.projection (v a) k) ∂ν :
          Lp ℝ 2 μ) : Ω → ℝ) := by
  have := hJoint.isProbabilityMeasure
  exact (conditional_ae (GaussianFiniteProjection.sigma_le W k) _).symm.trans
    (by rw [conditional_integral W hLaw hJoint ν v
      (integrable_value W hLaw ν v hv R hR) k hk])


omit hLaw hJoint ν in
/-- Finite observations make the projected exponential jointly measurable,
without assuming joint measurability of arbitrary isonormal evaluations. -/
theorem measurable_cylinder_product (v : A → H) (hv : StronglyMeasurable v) (k : ι → H) :
    Measurable (fun z : A × Ω ↦ GaussianFiniteProjection.cylinder W (v z.1) k z.2) := by
  have hc (i : ι) : Measurable (fun a ↦ FiniteOrthogonalProjection.coefficient (v a) k i) := by
    unfold FiniteOrthogonalProjection.coefficient
    exact (((continuous_id.inner continuous_const).comp_stronglyMeasurable
      hv).measurable).div_const _
  have hn : Measurable (fun a ↦ ‖FiniteOrthogonalProjection.projection (v a) k‖ ^ 2 / 2) :=
    (((continuous_projection k).comp_stronglyMeasurable hv).norm.measurable.pow_const 2).div_const 2
  unfold GaussianFiniteProjection.cylinder
  exact ((Finset.measurable_sum _ (fun i _ ↦
    ((hc i).comp measurable_fst).mul
      ((Lp.stronglyMeasurable (W (k i))).measurable.comp measurable_snd))).sub
    (hn.comp measurable_fst)).exp

omit hJoint ν in
theorem integral_cylinder_sq (h : H) (k : ι → H) :
    (∫ ω, GaussianFiniteProjection.cylinder W h k ω ^ 2 ∂μ) =
      Real.exp (‖FiniteOrthogonalProjection.projection h k‖ ^ 2) := by
  have he := GaussianWickExponential.integral_hilbert_rpow W hLaw
    (FiniteOrthogonalProjection.projection h k) 2
  simp only [Real.rpow_two] at he
  calc
    _ = ∫ ω, GaussianWickExponential.hilbert W
        (FiniteOrthogonalProjection.projection h k) ω ^ 2 ∂μ :=
      integral_congr_ae (by
        filter_upwards [GaussianFiniteProjection.hilbert_projection_ae W h k] with ω hω
        rw [hω])
    _ = _ := by convert he using 1; congr 1; ring

omit hJoint in
/-- The bounded-direction cylinder family has genuine product L² membership. -/
theorem memLp_cylinder_product [IsFiniteMeasure ν] (v : A → H)
    (hv : StronglyMeasurable v) (R : ℝ) (hR : ∀ a, ‖v a‖ ≤ R) (k : ι → H)
    (hk : ∀ i j, i ≠ j → inner ℝ (k i) (k j) = 0) :
    MemLp (fun z : A × Ω ↦ GaussianFiniteProjection.cylinder W (v z.1) k z.2)
      2 (ν.prod μ) := by
  have : IsProbabilityMeasure μ := (hLaw 0).isProbabilityMeasure
  have hm := (measurable_cylinder_product W v hv k).pow_const 2
  apply (memLp_two_iff_integrable_sq_norm
    (measurable_cylinder_product W v hv k).aestronglyMeasurable).mpr
  simp only [Real.norm_eq_abs, sq_abs]
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · exact Eventually.of_forall (fun a ↦
      (GaussianWickExponential.integrable_hilbert_rpow W hLaw
        (FiniteOrthogonalProjection.projection (v a) k) 2).congr (by
          filter_upwards [GaussianFiniteProjection.hilbert_projection_ae W (v a) k]
            with ω hω
          simp only [hω, Real.rpow_two]))
  · apply (integrable_const (Real.exp (R ^ 2))).mono'
      hm.aestronglyMeasurable.norm.integral_prod_right'
    exact Eventually.of_forall (fun a ↦ by
      simp only [norm_pow, Real.norm_eq_abs, sq_abs]
      rw [integral_cylinder_sq W hLaw, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (pow_le_pow_left₀ (norm_nonneg _)
        ((GaussianFiniteProjection.norm_projection_le (v a) k hk).trans (hR a)) 2))

omit hLaw hJoint in
/-- The literal finite-coordinate path integral. -/
def cylinderAverage (v : A → H) (k : ι → H) (ω : Ω) : ℝ :=
  ∫ a, GaussianFiniteProjection.cylinder W (v a) k ω ∂ν

omit hJoint in
theorem memLp_cylinderAverage [IsProbabilityMeasure ν] (v : A → H)
    (hv : StronglyMeasurable v) (R : ℝ) (hR : ∀ a, ‖v a‖ ≤ R) (k : ι → H)
    (hk : ∀ i j, i ≠ j → inner ℝ (k i) (k j) = 0) :
    MemLp (cylinderAverage W ν v k) 2 μ := by
  have : IsProbabilityMeasure μ := (hLaw 0).isProbabilityMeasure
  have hp := (memLp_cylinder_product W hLaw ν v hv R hR k hk).comp_measurePreserving
    (Measure.measurePreserving_swap (μ := μ) (ν := ν))
  exact ProductAverage.memLp_average (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num) hp

omit hJoint in
/-- The Bochner projected average has the literal finite-cylinder integral as representative.
Product integrability is proved before the pairing/Fubini exchange. -/
theorem integral_projected_ae [IsProbabilityMeasure ν] (v : A → H)
    (hv : StronglyMeasurable v) (R : ℝ) (hR : ∀ a, ‖v a‖ ≤ R) (k : ι → H)
    (hk : ∀ i j, i ≠ j → inner ℝ (k i) (k j) = 0) :
    ((∫ a, value W hLaw (FiniteOrthogonalProjection.projection (v a) k) ∂ν :
      Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] cylinderAverage W ν v k := by
  have : IsProbabilityMeasure μ := (hLaw 0).isProbabilityMeasure
  let g := (memLp_cylinderAverage W hLaw ν v hv R hR k hk).toLp (cylinderAverage W ν v k)
  have hint : Integrable (fun a ↦
      value W hLaw (FiniteOrthogonalProjection.projection (v a) k)) ν :=
    integrable_value W hLaw ν _ ((continuous_projection k).comp_stronglyMeasurable hv) R
      (fun a ↦ (GaussianFiniteProjection.norm_projection_le (v a) k hk).trans (hR a))
  have hp := memLp_cylinder_product W hLaw ν v hv R hR k hk
  have he : (∫ a, value W hLaw (FiniteOrthogonalProjection.projection (v a) k) ∂ν) = g := by
    apply L2BochnerIntegral.integral_eq_of_ae_representatives
      (f := fun a ω ↦ GaussianFiniteProjection.cylinder W (v a) k ω) _ _ hint
    · exact Eventually.of_forall (fun a ↦ (value_ae W hLaw _).trans
        (GaussianFiniteProjection.hilbert_projection_ae W (v a) k))
    · exact (hp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).prod_left_ae
    · exact MemLp.coeFn_toLp _
    · intro Z
      have hz : MemLp (fun z : A × Ω ↦ Z z.2) 2 (ν.prod μ) :=
        (Lp.memLp Z).comp_measurePreserving measurePreserving_snd
      apply ((hz.mul hp).integrable le_rfl).congr
      exact Eventually.of_forall (fun z ↦ by simp only [Real.inner_apply, Pi.mul_apply])
  rw [he]
  exact MemLp.coeFn_toLp _

/-- Conditional Gaussian integration passes through actual bounded-direction path averaging. -/
theorem condExp_integral_eq_cylinderAverage [IsProbabilityMeasure ν] (v : A → H)
    (hv : StronglyMeasurable v) (R : ℝ) (hR : ∀ a, ‖v a‖ ≤ R) (k : ι → H)
    (hk : ∀ i j, i ≠ j → inner ℝ (k i) (k j) = 0) :
    μ[((∫ a, value W hLaw (v a) ∂ν : Lp ℝ 2 μ) : Ω → ℝ) |
      GaussianFiniteProjection.sigma W k] =ᵐ[μ] cylinderAverage W ν v k :=
  (conditional_integral_of_bound W hLaw hJoint ν v hv R hR k hk).trans
    (integral_projected_ae W hLaw ν v hv R hR k hk)

end PAM.WickCylinderProjection
