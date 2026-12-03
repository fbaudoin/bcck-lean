module

public import BCCK.ColoredMildCompetitor
public import BCCK.GasketCanonicalRieszDilation
public import BCCK.RieszDiagonal

/-! # Local spatial integrability of the original raw colored competitor -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace BCCK.ColoredCompetitorLocalIntegrability

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
variable {K : X → X → ℝ≥0∞}

/-- A strictly positive local covariance lower bound controls the square of
the spatial absolute integral by the actual absolute covariance energy. -/
theorem local_mass_bound {A : Set X} {f : X → ℝ} (hf : Measurable f)
    {c : ℝ≥0∞} (hc : ∀ y ∈ A, ∀ z ∈ A, c ≤ AdmissibleTests.covariance μ K y z)
    (hA : MeasurableSet A) :
    c * (∫⁻ y in A, ENNReal.ofReal |f y| ∂μ) ^ 2 ≤ AdmissibleTests.energy μ K f := by
  let g : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |f y|
  have hg : Measurable g := (by simpa only [Real.norm_eq_abs] using hf.norm : Measurable (fun y ↦ |f y|)).ennreal_ofReal
  have heq :
      (∫⁻ y in A, ∫⁻ z in A, c * g y * g z ∂μ ∂μ) =
        c * (∫⁻ y in A, g y ∂μ) ^ 2 := by
    rw [lintegral_lintegral_mul (hg.const_mul c).aemeasurable hg.aemeasurable,
      lintegral_const_mul _ hg, pow_two, mul_assoc]
  rw [← heq]
  calc
    _ ≤ ∫⁻ y in A, ∫⁻ z in A, g y * g z * AdmissibleTests.covariance μ K y z ∂μ ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hA] with y hy
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hA] with z hz
      calc
        c * g y * g z ≤ AdmissibleTests.covariance μ K y z * g y * g z := by
          gcongr
          exact hc y hy z hz
        _ = _ := by ac_rfl
    _ ≤ _ := by
      apply (lintegral_mono' Measure.restrict_le_self)
      intro y
      exact lintegral_mono' Measure.restrict_le_self le_rfl

/-- Literal heat-weighted admissibility implies spatial (L^1) where the
terminal heat weight and the factor covariance have positive lower bounds. -/
theorem integrableOn_of_weighted_admissible {A : Set X} (hA : MeasurableSet A)
    {f w : X → ℝ} (hf : Measurable f)
    (h : AdmissibleTests.Admissible μ K (fun y ↦ w y * f y))
    {c : ℝ≥0∞} (hc₀ : c ≠ 0)
    (hc : ∀ y ∈ A, ∀ z ∈ A, c ≤ AdmissibleTests.covariance μ K y z)
    {b : ℝ} (hb : 0 < b) (hw : ∀ y ∈ A, b ≤ w y) :
    IntegrableOn f A μ := by
  have hbound := local_mass_bound μ h.1 hc hA
  have hweighted : (∫⁻ y in A, ENNReal.ofReal |w y * f y| ∂μ) ≠ ⊤ := by
    intro htop
    rw [htop, pow_two, ENNReal.top_mul_top, ENNReal.mul_top hc₀] at hbound
    exact h.2.not_ge hbound
  have hle : ENNReal.ofReal b * (∫⁻ y in A, ENNReal.ofReal |f y| ∂μ) ≤
      ∫⁻ y in A, ENNReal.ofReal |w y * f y| ∂μ := by
    rw [← lintegral_const_mul _ (by simpa only [Real.norm_eq_abs] using hf.norm : Measurable (fun y ↦ |f y|)).ennreal_ofReal]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hA] with y hy
    rw [← ENNReal.ofReal_mul hb.le, abs_mul, abs_of_nonneg (hb.le.trans (hw y hy))]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hw y hy) (abs_nonneg _))
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs]
  refine lt_top_iff_ne_top.mpr (fun htop ↦ hweighted (top_le_iff.mp ?_))
  simpa only [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hb).ne'] using hle

end BCCK.ColoredCompetitorLocalIntegrability

namespace BCCK.GasketColoredCompetitorLocalIntegrability

open GasketDilationSpace GasketDimensions GasketIntrinsicMetric GasketNormalizedMeasure

local instance : SigmaFinite normalized := GasketNormalizedMeasure.sigmaFinite

local notation "p" => GasketCanonicalHeat.kernel
local notation "hp" => GasketCanonicalHeat.measurable_kernel

/-- The genuine normalized factor covariance has a uniform strictly positive
lower bound on all pairs at bounded intrinsic separation, including the diagonal. -/
theorem covariance_lower (α : ℝ) (hα : 0 < α)
    (ha : Parameters.Admissible hausdorff walk α) (R : ℝ) (hR : 0 < R) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ y z : Space, distance y z ≤ R →
      c ≤ AdmissibleTests.covariance normalized (RieszKernel.kernel α p) y z := by
  obtain ⟨a,b,ha₀,_,h⟩ := GasketCanonicalRieszDilation.covariance_two_sided α hα ha
  obtain ⟨_,hw,d,D,hd,_,hheat⟩ := GasketCanonicalWalkDimension.walk_dimension
  have hexp : 2 * α * walk - hausdorff ≤ 0 := by
    have hh := (lt_div_iff₀ positive_walk).mp
      (GasketCanonicalSolutionDilation.color_range α ha).1
    linarith
  let c := ENNReal.ofReal (a * R ^ (2 * α * walk - hausdorff))
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos ha₀ (Real.rpow_pos_of_pos hR _))).ne'
  refine ⟨c,hc,fun y z hyz ↦ ?_⟩
  rw [RieszConvolution.factor_covariance normalized α hα p hp
    GasketCanonicalHeat.nonnegative_kernel GasketCanonicalHeat.symmetric_kernel
    (fun s hs t ht ↦ GasketCanonicalHeat.chapman_kolmogorov s t hs ht)]
  have hw₁ : 0 < walk - 1 := by linarith
  by_cases he : y = z
  · subst z
    rw [RieszDiagonal.kernel_eq_top p (2*α) (hausdorff/walk) d (by positivity) hd y]
    · exact le_top
    · intro t ht
      have hl := (hheat t ht y y).1
      rw [distance_self, Real.zero_rpow positive_walk.ne', zero_div,
        Real.zero_rpow (div_ne_zero one_ne_zero hw₁.ne')] at hl
      simpa using hl
  · have hpos : 0 < distance y z := (dist_pos.mpr he).trans_le (euclidean_le y z)
    exact le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hpos hyz hexp) ha₀.le)) (h y z he).1

/-- A positive-time genuine canonical heat row is uniformly positive on any
intrinsically bounded region. -/
theorem heat_lower (t : ℝ) (ht : 0 < t) (x : Space) (R : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ y : Space, distance x y ≤ R → b ≤ p t x y := by
  obtain ⟨_,hw,c,C,hc,hC,h⟩ := GasketCanonicalWalkDimension.walk_dimension
  let b := c * t ^ (-(hausdorff / walk)) *
    Real.exp (-C * (R ^ walk / t) ^ (1 / (walk-1)))
  have hb : 0 < b := by
    dsimp [b]
    positivity
  refine ⟨b,hb,fun y hy ↦ le_trans ?_ (h t ht x y).1⟩
  have hnonneg : 0 ≤ distance x y := ENNReal.toReal_nonneg
  dsimp [b]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hC.le)
  apply Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right (Real.rpow_le_rpow hnonneg hy (by linarith)) ht.le)
  exact (div_pos one_pos (by linarith : 0 < walk - 1)).le

/-- At almost every interior time/sample pair in any fixed horizon, the
literal raw field is spatially integrable on every measurably and
intrinsically bounded set. The exceptional set is independent of that region. -/
theorem field_locally_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [P.IsComplete] (α : ℝ) (hα : 0 < α)
    (ha : Parameters.Admissible hausdorff walk α)
    (D : IsonormalData.Data (RieszSobolev.Sobolev normalized α p hp) Ω P)
    (u : ColoredMildCompetitor.Field normalized p hp α D) (T : ℝ≥0) (x : Space) :
    ∀ᵐ q ∂(GivenScalarIntegral.timeMeasure T).prod P,
      q.1 ∈ Ioo (0 : ℝ) T →
      ∀ A : Set Space, MeasurableSet A →
        (∃ R : ℝ, 0 < R ∧ ∀ y ∈ A, distance x y ≤ R) →
        IntegrableOn (fun y ↦ u.value ((q.1.toNNReal,y),q.2)) A normalized := by
  filter_upwards [u.admissible T x] with q hadm
  intro hq A hA hbounded
  obtain ⟨R,hR,hRle⟩ := hbounded
  obtain ⟨c,hc₀,hc⟩ := covariance_lower α hα ha (2*R) (by positivity)
  obtain ⟨b,hb,hw⟩ := heat_lower ((T:ℝ)-q.1) (sub_pos.mpr hq.2) x R
  have hm : Measurable (fun y ↦ u.value ((q.1.toNNReal,y),q.2)) :=
    u.measurable_value.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  refine ColoredCompetitorLocalIntegrability.integrableOn_of_weighted_admissible normalized
    hA hm hadm hc₀ (fun y hy z hz ↦ hc y z ?_) hb (fun y hy ↦ ?_)
  · have h := distance_triangle y x z
    rw [distance_comm y x] at h
    linarith [hRle y hy,hRle z hz]
  · show b ≤ AdditiveHeatConvolution.kernel p T x (q.1,y)
    simpa only [AdditiveHeatConvolution.kernel, ite_eq_left hq] using hw y (hRle y hy)

end BCCK.GasketColoredCompetitorLocalIntegrability
