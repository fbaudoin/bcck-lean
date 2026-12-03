module

public import BCCK.AdmissibleTests
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Signed potentials of the full finite covariance-energy test class

The signed transform is an actual Bochner kernel integral. Its a.e. absolute
convergence and L² membership are derived from the full admissibility class.
Extended-real kernels may be infinite: `toReal` is used only inside the real
integral, with exact a.e. weighted integrability justified from finite energy.
The Riesz convolution and spectral identification remain separate obligations.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace BCCK.AdmissiblePotential

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  {K : X → X → ℝ≥0∞}

/-- Actual signed kernel transform; finite energy will justify absolute convergence a.e. -/
def potential (K : X → X → ℝ≥0∞) (f : X → ℝ) (x : X) : ℝ :=
  ∫ y, (K x y).toReal * f y ∂μ

/-- The signed kernel integrand has a genuine jointly measurable real realization. -/
theorem measurable_integrand (hK : Measurable (Function.uncurry K))
    {f : X → ℝ} (hf : Measurable f) :
    Measurable (fun p : X × X ↦ (K p.1 p.2).toReal * f p.2) :=
  hK.ennreal_toReal.mul (hf.comp measurable_snd)

/-- The actual signed integral is measurable, even before its a.e. convergence is proved. -/
theorem measurable_potential (hK : Measurable (Function.uncurry K))
    {f : X → ℝ} (hf : Measurable f) : Measurable (potential μ K f) :=
  (measurable_integrand hK hf).stronglyMeasurable.integral_prod_right'.measurable

omit [MeasurableSpace X] in
/-- Taking the real representative of the weighted absolute kernel is exact everywhere. -/
theorem norm_integrand (f : X → ℝ) (x y : X) :
    ‖(K x y).toReal * f y‖ = (K x y * ENNReal.ofReal |f y|).toReal := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs,
    abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]

omit [SFinite μ] in
/-- Finiteness of the actual absolute potential proves row integrability. -/
theorem integrable_row (hK : Measurable (Function.uncurry K))
    {f : X → ℝ} (hf : Measurable f) {x : X}
    (hx : AdmissibleTests.absolutePotential μ K f x < ⊤) :
    Integrable (fun y ↦ (K x y).toReal * f y) μ := by
  have hm : Measurable (fun y ↦ K x y * ENNReal.ofReal |f y|) :=
    (hK.comp (measurable_const.prodMk measurable_id)).mul
      (measurable_norm.comp hf).ennreal_ofReal
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hx.ne
  have hnorm : Integrable (fun y ↦ ‖(K x y).toReal * f y‖) μ := by
    simpa only [norm_integrand f] using hi
  exact (integrable_norm_iff
    ((measurable_integrand hK hf).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mp hnorm

/-- Admissibility supplies absolute convergence for almost every spatial row. -/
theorem integrable_row_ae (hK : Measurable (Function.uncurry K))
    {f : X → ℝ} (hf : AdmissibleTests.Admissible μ K f) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ (K x y).toReal * f y) μ := by
  filter_upwards [AdmissibleTests.absolutePotential_ae_lt_top μ hK hf] with x hx
  exact integrable_row μ hK hf.1 hx

omit [SFinite μ] in
/-- The signed transform is bounded by its actual nonnegative extended-real potential. -/
theorem enorm_potential_le {f : X → ℝ} (x : X) :
    ‖potential μ K f x‖ₑ ≤ AdmissibleTests.absolutePotential μ K f x := by
  apply (enorm_integral_le_lintegral_enorm _).trans
  apply lintegral_mono
  intro y
  dsimp only
  rw [Real.enorm_eq_ofReal_abs, ← Real.norm_eq_abs, norm_integrand f]
  exact ENNReal.ofReal_toReal_le

/-- The actual signed transform belongs to L² on the whole admissible class. -/
theorem memLp_potential (hK : Measurable (Function.uncurry K))
    {f : X → ℝ} (hf : AdmissibleTests.Admissible μ K f) :
    MemLp (potential μ K f) 2 μ := by
  have hm : AEStronglyMeasurable (potential μ K f) μ :=
    (measurable_potential μ hK hf.1).aestronglyMeasurable
  change eLpNorm (potential μ K f) 2 μ < ⊤
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num) hm]
  have hle : (∫⁻ x, ‖potential μ K f x‖ₑ ^ (2 : ℝ) ∂μ) ≤
      ∫⁻ x, AdmissibleTests.absolutePotential μ K f x ^ 2 ∂μ := by
    apply lintegral_mono
    intro x
    simpa only [ENNReal.rpow_two] using pow_le_pow_left' (enorm_potential_le μ x) 2
  simpa only [ENNReal.toReal_ofNat] using
    hle.trans_lt ((AdmissibleTests.energy_eq_square μ hK hf.1) ▸ hf.2)

omit [SFinite μ] in
/-- The actual absolute row integral equals the real value of the absolute potential. -/
theorem integral_norm_row (hK : Measurable (Function.uncurry K))
    {f : X → ℝ} (hf : Measurable f) {x : X}
    (hx : AdmissibleTests.absolutePotential μ K f x < ⊤) :
    (∫ y, ‖(K x y).toReal * f y‖ ∂μ) =
      (AdmissibleTests.absolutePotential μ K f x).toReal := by
  simp_rw [norm_integrand f]
  have hm : Measurable (fun y ↦ K x y * ENNReal.ofReal |f y|) :=
    (hK.comp (measurable_const.prodMk measurable_id)).mul
      (measurable_norm.comp hf).ennreal_ofReal
  exact integral_toReal hm.aemeasurable (ae_lt_top hm hx.ne)

/-- Addition of actual signed potentials holds almost everywhere on the full test class. -/
theorem potential_add_ae (hK : Measurable (Function.uncurry K))
    {f g : X → ℝ} (hf : AdmissibleTests.Admissible μ K f)
    (hg : AdmissibleTests.Admissible μ K g) :
    potential μ K (f + g) =ᵐ[μ] potential μ K f + potential μ K g := by
  filter_upwards [integrable_row_ae μ hK hf, integrable_row_ae μ hK hg] with x hxf hxg
  simp only [potential, Pi.add_apply, mul_add]
  exact integral_add hxf hxg

omit [SFinite μ] in
/-- Scalar multiplication of the actual signed potential retains its real coefficient. -/
theorem potential_smul (c : ℝ) (f : X → ℝ) :
    potential μ K (c • f) = c • potential μ K f := by
  funext x
  simp only [potential, Pi.smul_apply, smul_eq_mul]
  simp_rw [show ∀ y, (K x y).toReal * (c * f y) = c * ((K x y).toReal * f y) by
    intro y; ring]
  exact integral_const_mul c _

/-- The actual kernel potential defines a linear L² map on all covariance-finite tests. -/
def transform (hK : Measurable (Function.uncurry K)) :
    AdmissibleTests.space μ hK →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := (memLp_potential μ hK f.property).toLp (potential μ K f)
  map_add' f g := by
    rw [← MemLp.toLp_add (memLp_potential μ hK f.property)
      (memLp_potential μ hK g.property)]
    apply MemLp.toLp_congr
    exact potential_add_ae μ hK f.property g.property
  map_smul' c f := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul c (memLp_potential μ hK f.property)]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall (congrFun (potential_smul μ c f))

/-- The L² realization represents the actual signed kernel integral almost everywhere. -/
theorem transform_ae_eq (hK : Measurable (Function.uncurry K))
    (f : AdmissibleTests.space μ hK) :
    (transform μ hK f : X → ℝ) =ᵐ[μ] potential μ K f :=
  (memLp_potential μ hK f.property).coeFn_toLp

end BCCK.AdmissiblePotential
