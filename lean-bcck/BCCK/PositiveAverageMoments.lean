module
public import PAM.PositiveWeightComparison

/-! # Genuine nonnegative weighted moment averages without a mean normalization -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace BCCK.PositiveAverageMoments

variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {ρ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Actual finite deterministic mass and uniform first moments give an integrable product. -/
theorem integrable_mul {A : Z → ℝ} (hmA : Measurable A) (hnA : ∀ z, 0 ≤ A z)
    (hiA : Integrable A ρ) {B : Z × Ω → ℝ}
    (hm : Measurable B) (hn : ∀ q, 0 ≤ B q)
    (C : ℝ) (hi : ∀ z, Integrable (fun ω ↦ B (z,ω)) P)
    (hb : ∀ z, (∫ ω, B (z,ω) ∂P) ≤ C) :
    Integrable (fun q : Z × Ω ↦ A q.1 * B q) (ρ.prod P) := by
  have hmeas := (hmA.comp measurable_fst).mul hm
  apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (fun z ↦ (hi z).const_mul (A z)),?_⟩
  apply (hiA.const_mul C).mono' hmeas.norm.aestronglyMeasurable.integral_prod_right'
  apply Eventually.of_forall
  intro z
  change |∫ ω, |A z * B (z,ω)| ∂P| ≤ C * A z
  simp only [abs_of_nonneg (mul_nonneg (hnA z) (hn _))]
  rw [abs_of_nonneg (integral_nonneg (fun ω ↦ mul_nonneg (hnA z) (hn (z,ω)))),
    integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (hb z) (hnA z)).trans_eq (mul_comm _ _)

/-- Uniform section powers yield first moments before taking any spatial or temporal integral. -/
theorem section_first {U : Ω → ℝ} (hm : Measurable U) (hn : ∀ ω, 0 ≤ U ω)
    (q : ℝ) (hq : 1 ≤ q) (C : ℝ) (hi : Integrable (fun ω ↦ U ω ^ q) P)
    (hb : (∫ ω, U ω ^ q ∂P) ≤ C) :
    Integrable U P ∧ (∫ ω, U ω ∂P) ≤ 1 + C := by
  have hdom (ω : Ω) : U ω ≤ 1 + U ω ^ q := by
    by_cases hh : U ω ≤ 1
    · exact hh.trans (le_add_of_nonneg_right (Real.rpow_nonneg (hn ω) _))
    · have hh' := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hh) hq
      rw [Real.rpow_one] at hh'
      exact hh'.trans (le_add_of_nonneg_left (by norm_num))
  have hI := (integrable_const (1 : ℝ)).add hi
  have hU : Integrable U P := hI.mono' hm.aestronglyMeasurable
    (Eventually.of_forall (fun ω ↦ by rw [Real.norm_of_nonneg (hn ω)]; exact hdom ω))
  refine ⟨hU, (integral_mono hU hI hdom).trans ?_⟩
  change (∫ ω, 1 + U ω ^ q ∂P) ≤ 1 + C
  rw [integral_add (integrable_const (1 : ℝ)) hi, integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith only [hb]

/-- A uniform positive moment bound gives a true probability-averaged moment, by Jensen. -/
theorem probability_le [IsProbabilityMeasure ρ] {B : Z × Ω → ℝ}
    (hm : Measurable B) (hn : ∀ q, 0 ≤ B q) (p : ℝ) (hp : 1 ≤ p)
    (C : ℝ) (hi : ∀ z, Integrable (fun ω ↦ B (z,ω)^p) P)
    (hb : ∀ z, (∫ ω, B (z,ω)^p ∂P) ≤ C) :
    Integrable (fun ω ↦ (∫ z, B (z,ω) ∂ρ)^p) P ∧
      (∫ ω, (∫ z, B (z,ω) ∂ρ)^p ∂P) ≤ C := by
  have hp0 : 0 ≤ p := (zero_le_one.trans hp)
  have hfirst (z : Z) := section_first (hm.comp measurable_prodMk_left)
    (fun ω ↦ hn (z,ω)) p hp C (hi z) (hb z)
  have hB := PAM.PositiveWeightComparison.integrable_product (ρ := ρ) hm hn
    (fun z ↦ (hfirst z).1) (fun z ↦ (hfirst z).2)
  have hP := PAM.PositiveWeightComparison.integrable_product (ρ := ρ) (hm.pow_const p)
    (fun q ↦ Real.rpow_nonneg (hn q) p) hi hb
  have hUpper : ∀ᵐ ω ∂P, (∫ z, B (z,ω) ∂ρ)^p ≤ ∫ z, B (z,ω)^p ∂ρ := by
    filter_upwards [hB.prod_left_ae,hP.prod_left_ae] with ω hω hωp
    exact (convexOn_rpow hp).map_integral_le
      ((continuous_id.rpow_const (fun _ ↦ Or.inr hp0)).continuousOn) isClosed_Ici
      (Eventually.of_forall (fun z ↦ hn (z,ω))) hω hωp
  have hA : Integrable (fun ω ↦ (∫ z, B (z,ω) ∂ρ)^p) P := by
    apply hP.integral_prod_right.mono'
      (hB.integral_prod_right.aemeasurable.pow_const p).aestronglyMeasurable
    filter_upwards [hUpper] with ω hω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (integral_nonneg (fun z ↦ hn (z,ω))) p)]
    exact hω
  refine ⟨hA,?_⟩
  calc
    _ ≤ ∫ ω, ∫ z, B (z,ω)^p ∂ρ ∂P := integral_mono_ae hA hP.integral_prod_right hUpper
    _ = ∫ z, ∫ ω, B (z,ω)^p ∂P ∂ρ := (integral_integral_swap hP).symm
    _ ≤ ∫ _ : Z, C ∂ρ := integral_mono hP.integral_prod_left (integrable_const C) hb
    _ = C := by simp

/-- Weighted Jensen keeps the exact deterministic mass power, including zero weight. -/
theorem weighted_le {A : Z → ℝ} (hmA : Measurable A) (hnA : ∀ z, 0 ≤ A z) (hiA : Integrable A ρ)
    {B : Z × Ω → ℝ} (hm : Measurable B) (hn : ∀ q, 0 ≤ B q)
    (p : ℝ) (hp : 1 ≤ p) (C : ℝ)
    (hi : ∀ z, Integrable (fun ω ↦ B (z,ω)^p) P)
    (hb : ∀ z, (∫ ω, B (z,ω)^p ∂P) ≤ C) :
    Integrable (fun ω ↦ (∫ z, A z * B (z,ω) ∂ρ)^p) P ∧
      (∫ ω, (∫ z, A z * B (z,ω) ∂ρ)^p ∂P) ≤ C*(∫ z, A z ∂ρ)^p := by
  let M := ∫ z, A z ∂ρ
  have hM0 : 0 ≤ M := integral_nonneg hnA
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  by_cases hM : M = 0
  · have hA := (integral_eq_zero_iff_of_nonneg hnA hiA).mp hM
    have hz (ω : Ω) : (∫ z, A z*B (z,ω) ∂ρ) = 0 := by
      let g : Z → ℝ := fun z ↦ A z * B (z,ω)
      have he : g =ᵐ[ρ] (0 : Z → ℝ) := by
        filter_upwards [hA] with z hz
        change A z * B (z,ω) = 0
        rw [show A z = 0 from hz,zero_mul]
      exact (integral_congr_ae he).trans (integral_zero _ _)
    simp only [hz, Real.zero_rpow hp0, show (∫ z, A z ∂ρ) = 0 from hM,integral_zero,mul_zero]
    exact ⟨integrable_zero _ _ _,le_rfl⟩
  let ν := ρ.withDensity (fun z ↦ ENNReal.ofReal (A z/M))
  have hq (z : Z) : 0 ≤ A z/M := div_nonneg (hnA z) hM0
  let : IsProbabilityMeasure ν := by
    constructor
    dsimp only [ν]
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hiA.div_const M) (Eventually.of_forall hq),integral_div]
    change ENNReal.ofReal (M/M) = 1
    rw [div_self hM,ENNReal.ofReal_one]
  have hν (g : Z → ℝ) : (∫ z, g z ∂ν) = (∫ z, A z*g z ∂ρ)/M := by
    rw [integral_withDensity_eq_integral_toReal_smul (hmA.div_const M).ennreal_ofReal
      (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal (hq _),smul_eq_mul,div_mul_eq_mul_div,integral_div]
  have hscale (ω : Ω) : (∫ z, A z*B (z,ω) ∂ρ)^p =
      M^p*(∫ z, B (z,ω) ∂ν)^p := by
    rw [hν,Real.div_rpow (integral_nonneg (fun z ↦ mul_nonneg (hnA z) (hn _))) hM0]
    exact (mul_div_cancel₀ _ ((Real.rpow_ne_zero hM0 hp0).mpr hM)).symm
  have h := probability_le (ρ := ν) hm hn p hp C hi hb
  refine ⟨by simpa only [hscale] using h.1.const_mul (M^p),?_⟩
  simp only [hscale,integral_const_mul,mul_comm C]
  exact mul_le_mul_of_nonneg_left h.2 (Real.rpow_nonneg hM0 p)

omit [IsProbabilityMeasure P] in
/-- The product moment uses the original two section moments even for correlated variables. -/
theorem product_abs_le (p : ℝ) (U V : Ω → ℝ) (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hiU : Integrable (fun ω ↦ |U ω| ^ p) P) (hiV : Integrable (fun ω ↦ |V ω| ^ p) P)
    (C : ℝ) (hbU : (∫ ω, |U ω| ^ p ∂P) ≤ C) (hbV : (∫ ω, |V ω| ^ p ∂P) ≤ C) :
    Integrable (fun ω ↦ (|U ω| * |V ω|)^(p/2)) P ∧
      (∫ ω, (|U ω| * |V ω|)^(p/2) ∂P) ≤ C := by
  let A (ω : Ω) := (|U ω| * |V ω|)^(p/2)
  let B (ω : Ω) := (|U ω| ^ p+|V ω| ^ p)/2
  have hBi : Integrable B P := (hiU.add hiV).div_const 2
  have hAn (ω : Ω) : 0 ≤ A ω := Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _
  have hAB (ω : Ω) : A ω ≤ B ω := by
    have he (x : ℝ) (hx : 0 ≤ x) : (x^(p/2))^(2 : ℕ) = x^p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
      push_cast
      congr 1
      ring
    dsimp only [A,B]
    rw [Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← he _ (abs_nonneg _), ← he _ (abs_nonneg _)]
    nlinarith only [sq_nonneg (|U ω| ^ (p/2) - |V ω| ^ (p/2))]
  have hm : AEMeasurable A P :=
    ((continuous_abs.measurable.comp_aemeasurable hU).mul
      (continuous_abs.measurable.comp_aemeasurable hV)).pow_const _
  have hAi : Integrable A P := hBi.mono' hm.aestronglyMeasurable
    (Eventually.of_forall (fun ω ↦ by rw [Real.norm_of_nonneg (hAn ω)]; exact hAB ω))
  refine ⟨hAi,(integral_mono hAi hBi hAB).trans ?_⟩
  change (∫ ω, (|U ω| ^ p+|V ω| ^ p)/2 ∂P) ≤ C
  rw [integral_div,integral_add hiU hiV]
  linarith

end BCCK.PositiveAverageMoments
