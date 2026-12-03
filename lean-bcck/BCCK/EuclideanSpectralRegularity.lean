module
public import BCCK.EuclideanRieszSpectralMeasure
public import BCCK.SpectralWeightScale

/-! # The exact strengthened spectral condition on the original Euclidean covariance -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform SchwartzMap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanSpectralRegularity

open EuclideanGaussianHeat EuclideanRieszFrequencyMellin EuclideanRieszSpectralMeasure
variable (n : ℕ)
local notation "Xₙ" => Space n
local notation "νₙ" => (volume : Measure (Space n))

/-- The strengthened spectral weight in Chen–Huang's regularity condition. -/
def strengthened (a : ℝ) (ξ : Xₙ) : ℝ := (1+‖ξ‖^2)^(a-1)

/-- The condition on the actual colored spectral measure has the exact Euclidean threshold. -/
theorem colored_iff (hn : 0 < n) (α a : ℝ) (hgap : 0 < (n:ℝ)-4*α) (ha : a ≤ 1) :
    Integrable (strengthened n a) (spectral n (2*α)) ↔ a < (2+4*α-n)/2 := by
  let A := (4*Real.pi^2)^(-(2*α))
  have hA : 0 < A := Real.rpow_pos_of_pos (by positivity) _
  have hm : Measurable (fun x : Xₙ ↦ ENNReal.ofReal (weight n (2*α) x)) := by
    unfold weight frequencyWeight
    fun_prop
  unfold spectral
  rw [integrable_withDensity_iff_integrable_smul' hm (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  have he : (fun x : Xₙ ↦ (ENNReal.ofReal (weight n (2*α) x)).toReal • strengthened n a x) =
      fun x ↦ A * EuclideanRieszSpectralCondition.density n α a x := by
    funext x
    have hx : 0 ≤ weight n (2*α) x := Real.rpow_nonneg (frequencyWeight_nonneg n x) _
    rw [ENNReal.toReal_ofReal hx,smul_eq_mul,weight_eq]
    unfold strengthened EuclideanRieszSpectralCondition.density
    rw [show -(2*(2*α)) = -4*α by ring,show a-1 = -(1-a) by ring,
      Real.rpow_neg (by positivity : 0 ≤ 1+‖x‖^2),div_eq_mul_inv,mul_assoc]
  rw [he,integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hA.ne')]
  exact EuclideanRieszSpectralCondition.integrable_iff n hn α a hgap ha

/-- The spatial white-noise covariance at the origin is the Dirac measure and
its Fourier transform is the actual Euclidean Lebesgue spectral measure. -/
theorem white_fourier :
    𝓕 ((Measure.dirac (0:Xₙ)).toTemperedDistribution) = (νₙ).toTemperedDistribution := by
  ext g
  rw [TemperedDistribution.fourier_apply]
  change (∫ x : Xₙ, (𝓕 g) x ∂Measure.dirac (0:Xₙ)) = ∫ x : Xₙ, g x ∂νₙ
  rw [integral_dirac]
  rw [SchwartzMap.fourier_coe,Real.fourier_eq]
  simp

/-- The spectral measure of the admissible Euclidean white endpoint gives the
same limiting spatial order one half and time order one quarter. -/
theorem white_iff (a : ℝ) (ha : a ≤ 1) :
    Integrable (strengthened 1 a) (volume : Measure (Space 1)) ↔ a < 1/2 := by
  have h := EuclideanRieszSpectralCondition.integrable_iff 1 (by norm_num) 0 a (by norm_num) ha
  have he : EuclideanRieszSpectralCondition.density 1 0 a = strengthened 1 a := by
    funext x
    unfold strengthened EuclideanRieszSpectralCondition.density
    rw [mul_zero,Real.rpow_zero,one_div,show a-1 = -(1-a) by ring,Real.rpow_neg (by positivity)]
  rw [he] at h
  convert h using 1
  norm_num

/-- The strict time and space orders obtained by varying the admissible spectral
parameter coincide with the Euclidean colored source thresholds. -/
theorem colored_orders (hn : 0 < n) (α δt δx c : ℝ) (hc : 0 < c)
    (hgap : 0 < (n:ℝ)-4*α) (hgap₂ : (n:ℝ)-4*α < 2) :
    (∃ a ∈ Ioc (0:ℝ) 1,
      Integrable (fun x : Xₙ ↦ (1+c*‖x‖^2)^(a-1)) (spectral n (2*α)) ∧
      δt < a/2 ∧ δx < a) ↔ δt < (2+4*α-n)/4 ∧ δx < (2+4*α-n)/2 := by
  have h (a : ℝ) (ha : a ≤ 1) :
      Integrable (fun x : Xₙ ↦ (1+c*‖x‖^2)^(a-1)) (spectral n (2*α)) ↔
        Integrable (EuclideanRieszSpectralCondition.density n α a) νₙ :=
    (SpectralWeightScale.integrable_iff (spectral n (2*α)) (fun x : Xₙ ↦ ‖x‖^2)
      (by fun_prop) (fun _ ↦ sq_nonneg _) c (a-1) hc (sub_nonpos.mpr ha)).trans
      ((colored_iff n hn α a hgap ha).trans
        (EuclideanRieszSpectralCondition.integrable_iff n hn α a hgap ha).symm)
  rw [← EuclideanRieszSpectralCondition.strict_orders_iff n hn α δt δx hgap hgap₂]
  constructor
  · rintro ⟨a,ha,hI,ht,hx⟩
    exact ⟨a,ha,(h a ha.2).mp hI,ht,hx⟩
  · rintro ⟨a,ha,hI,ht,hx⟩
    exact ⟨a,ha,(h a ha.2).mpr hI,ht,hx⟩

/-- In dimension one the actual white spectral measure yields every strict pair
below the time threshold one quarter and the space threshold one half. -/
theorem white_orders (δt δx c : ℝ) (hc : 0 < c) :
    (∃ a ∈ Ioc (0:ℝ) 1,
      Integrable (fun x : Space 1 ↦ (1+c*‖x‖^2)^(a-1)) (volume : Measure (Space 1)) ∧
      δt < a/2 ∧ δx < a) ↔ δt < 1/4 ∧ δx < 1/2 := by
  have h (a : ℝ) (ha : a ≤ 1) :
      Integrable (fun x : Space 1 ↦ (1+c*‖x‖^2)^(a-1)) (volume : Measure (Space 1)) ↔
        Integrable (EuclideanRieszSpectralCondition.density 1 0 a) (volume : Measure (Space 1)) := by
    have he := EuclideanRieszSpectralCondition.integrable_iff 1 (by norm_num) 0 a (by norm_num) ha
    norm_num at he
    exact (SpectralWeightScale.integrable_iff _ (fun x : Space 1 ↦ ‖x‖^2)
      (by fun_prop) (fun _ ↦ sq_nonneg _) c (a-1) hc (sub_nonpos.mpr ha)).trans
      ((white_iff a ha).trans he.symm)
  have hs := EuclideanRieszSpectralCondition.strict_orders_iff 1 (by norm_num) 0 δt δx
    (by norm_num) (by norm_num)
  norm_num at hs
  rw [← hs]
  constructor
  · rintro ⟨a,ha,hI,ht,hx⟩
    exact ⟨a,ha,(h a ha.2).mp hI,ht,hx⟩
  · rintro ⟨a,ha,hI,ht,hx⟩
    exact ⟨a,ha,(h a ha.2).mpr hI,ht,hx⟩

end BCCK.EuclideanSpectralRegularity
