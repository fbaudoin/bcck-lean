module
public import PAM.GaussianMehlerLp
/-! # Exact positivity and zero events for one Gaussian Mehler coordinate

The conditional one-coordinate Gaussian law is nondegenerate for |a|<1 and
has exactly the original standard coordinate's null sets. The extended-integral
zero criterion persists after averaging ANY remaining measure; no integrability
or equivalence of infinite-dimensional conditional laws is assumed. The actual
copied-average L² operator is positivity improving in this one-coordinate case.
This is a finite-block foundation, not yet positivity improvement of full damping.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.GaussianMehlerPositivity

/-- A nondegenerate finite Gaussian coordinate has the same null sets as standard Gaussian. -/
theorem gaussian_ae_eq_zero_iff (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (f : ℝ → ℝ) :
    f =ᵐ[gaussianReal m v] 0 ↔ f =ᵐ[gaussianReal 0 1] 0 := by
  have h₁ : gaussianReal m v ≪ gaussianReal 0 1 :=
    (gaussianReal_absolutelyContinuous m hv).trans
      (gaussianReal_absolutelyContinuous' 0 (by norm_num))
  have h₂ : gaussianReal 0 1 ≪ gaussianReal m v :=
    (gaussianReal_absolutelyContinuous 0 (by norm_num)).trans
      (gaussianReal_absolutelyContinuous' m hv)
  exact ⟨h₂.ae_eq, h₁.ae_eq⟩

/-- The one-coordinate conditional Gaussian mixture is explicitly nondegenerate. -/
theorem hasLaw_section (a x : ℝ) (ha : |a| < 1) :
    HasLaw (fun y : ℝ ↦ a*x + Real.sqrt (1-a^2)*y)
      (gaussianReal (a*x) ⟨1-a^2, by nlinarith [sq_abs a, abs_nonneg a]⟩)
      (gaussianReal 0 1) := by
  have hpos : 0 < 1-a^2 := by nlinarith [sq_abs a, abs_nonneg a]
  have hid : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_id.aemeasurable, by simp⟩
  have hm := gaussianReal_const_add (gaussianReal_const_mul hid (Real.sqrt (1-a^2))) (a*x)
  have hv : NNReal.mk (Real.sqrt (1-a^2)^2) (sq_nonneg _) =
      (⟨1-a^2, hpos.le⟩ : ℝ≥0) := by
    apply NNReal.coe_injective
    exact Real.sq_sqrt hpos.le
  rw [hv, mul_one] at hm
  simpa only [mul_zero, zero_add, id_eq] using hm

/-- The nonnegative extended integral has exactly the same zero set for every retained
coordinate, with no integrability premise. This is the finite-block tail-event seam. -/
theorem lintegral_section_eq_zero_iff (a x : ℝ) (ha : |a| < 1)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, f (a*x + Real.sqrt (1-a^2)*y) ∂gaussianReal 0 1) = 0 ↔
      f =ᵐ[gaussianReal 0 1] 0 := by
  let g : ℝ → ℝ := fun y ↦ a*x + Real.sqrt (1-a^2)*y
  let v : ℝ≥0 := ⟨1-a^2, by nlinarith [sq_abs a, abs_nonneg a]⟩
  have hv : v ≠ 0 := by
    intro he
    have hv0 : 1-a^2 = 0 := congrArg (fun z : ℝ≥0 ↦ (z : ℝ)) he
    nlinarith [sq_abs a, abs_nonneg a]
  have hLaw : HasLaw g (gaussianReal (a*x) v) (gaussianReal 0 1) := hasLaw_section a x ha
  have hg : Measurable g := by fun_prop
  change (∫⁻ y, (f ∘ g) y ∂gaussianReal 0 1) = 0 ↔ _
  rw [lintegral_eq_zero_iff (hf.comp hg)]
  have hzero : f =ᵐ[(gaussianReal 0 1).map g] 0 ↔
      (f ∘ g) =ᵐ[gaussianReal 0 1] 0 :=
    ae_map_iff hLaw.aemeasurable (measurableSet_eq_fun hf measurable_const)
  rw [← hzero, hLaw.map_eq]
  have h₁ : gaussianReal (a*x) v ≪ gaussianReal 0 1 :=
    (gaussianReal_absolutelyContinuous (a*x) hv).trans
      (gaussianReal_absolutelyContinuous' 0 (by norm_num))
  have h₂ : gaussianReal 0 1 ≪ gaussianReal (a*x) v :=
    (gaussianReal_absolutelyContinuous 0 (by norm_num)).trans
      (gaussianReal_absolutelyContinuous' (a*x) hv)
  exact ⟨h₂.ae_eq, h₁.ae_eq⟩

/-- Averaging any remaining coordinates does not restore dependence of the zero event
on this retained coordinate. The remaining measure may be arbitrary. -/
theorem lintegral_tail_zero_iff {B : Type*} [MeasurableSpace B] (ν : Measure B)
    (a x : ℝ) (ha : |a| < 1) (f : ℝ × B → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ b, ∫⁻ y, f (a*x + Real.sqrt (1-a^2)*y, b) ∂gaussianReal 0 1 ∂ν) = 0 ↔
      (∫⁻ b, ∫⁻ y, f (y,b) ∂gaussianReal 0 1 ∂ν) = 0 := by
  have hl : Measurable (fun b : B ↦
      ∫⁻ y, f (a*x + Real.sqrt (1-a^2)*y, b) ∂gaussianReal 0 1) :=
    (hf.comp (show Measurable (fun q : B × ℝ ↦
      (a*x + Real.sqrt (1-a^2)*q.2,q.1)) by fun_prop)).lintegral_prod_right'
  have hr : Measurable (fun b : B ↦ ∫⁻ y, f (y,b) ∂gaussianReal 0 1) :=
    (hf.comp measurable_swap).lintegral_prod_right'
  rw [lintegral_eq_zero_iff hl, lintegral_eq_zero_iff hr]
  apply Filter.eventually_congr
  apply Eventually.of_forall
  intro b
  exact (lintegral_section_eq_zero_iff a x ha (fun y ↦ f (y,b))
    (hf.comp measurable_prodMk_right)).trans
      (lintegral_eq_zero_iff (hf.comp measurable_prodMk_right)).symm

/-- A conditional section vanishes exactly when its nonnegative input vanishes.
Integrability is genuine; it is supplied by Fubini a.e. in Mehler applications. -/
theorem integral_section_eq_zero_iff (a x : ℝ) (ha : |a| < 1)
    (f : ℝ → ℝ) (hf : Measurable f) (hn : 0 ≤ᵐ[gaussianReal 0 1] f)
    (hi : Integrable (fun y : ℝ ↦ f (a*x + Real.sqrt (1-a^2)*y)) (gaussianReal 0 1)) :
    (∫ y, f (a*x + Real.sqrt (1-a^2)*y) ∂gaussianReal 0 1) = 0 ↔
      f =ᵐ[gaussianReal 0 1] 0 := by
  let g : ℝ → ℝ := fun y ↦ a*x + Real.sqrt (1-a^2)*y
  let v : ℝ≥0 := ⟨1-a^2, by nlinarith [sq_abs a, abs_nonneg a]⟩
  have hv : v ≠ 0 := by
    intro he
    have hv0 : 1-a^2 = 0 := congrArg (fun z : ℝ≥0 ↦ (z : ℝ)) he
    nlinarith [sq_abs a, abs_nonneg a]
  have hLaw : HasLaw g (gaussianReal (a*x) v) (gaussianReal 0 1) := hasLaw_section a x ha
  have hc : gaussianReal (a*x) v ≪ gaussianReal 0 1 :=
    (gaussianReal_absolutelyContinuous (a*x) hv).trans
      (gaussianReal_absolutelyContinuous' 0 (by norm_num))
  have hn' : 0 ≤ᵐ[gaussianReal 0 1] (f ∘ g) := by
    have hh : ∀ᵐ z ∂(gaussianReal 0 1).map g, 0 ≤ f z := hLaw.map_eq.symm ▸ hc.ae_le hn
    exact ae_of_ae_map hLaw.aemeasurable hh
  change (∫ y, (f ∘ g) y ∂gaussianReal 0 1) = 0 ↔ _
  rw [integral_eq_zero_iff_of_nonneg_ae hn' hi]
  have hzero : f =ᵐ[(gaussianReal 0 1).map g] 0 ↔
      (f ∘ g) =ᵐ[gaussianReal 0 1] 0 :=
    ae_map_iff hLaw.aemeasurable (measurableSet_eq_fun hf measurable_const)
  rw [← hzero, hLaw.map_eq]
  exact gaussian_ae_eq_zero_iff (a*x) v hv f

/-- Nonzero nonnegative data have strictly positive conditional Mehler averages. -/
theorem integral_section_pos (a x : ℝ) (ha : |a| < 1)
    (f : ℝ → ℝ) (hf : Measurable f) (hn : 0 ≤ᵐ[gaussianReal 0 1] f)
    (hz : ¬ f =ᵐ[gaussianReal 0 1] 0)
    (hi : Integrable (fun y : ℝ ↦ f (a*x + Real.sqrt (1-a^2)*y)) (gaussianReal 0 1)) :
    0 < ∫ y, f (a*x + Real.sqrt (1-a^2)*y) ∂gaussianReal 0 1 := by
  have hne := not_congr (integral_section_eq_zero_iff a x ha f hf hn hi)
  have hh : (∫ y, f (a*x + Real.sqrt (1-a^2)*y) ∂gaussianReal 0 1) ≠ 0 := hne.mpr hz
  have hLaw := hasLaw_section a x ha
  have hv : (⟨1-a^2, by nlinarith [sq_abs a, abs_nonneg a]⟩ : ℝ≥0) ≠ 0 := by
    intro he
    have hv0 : 1-a^2 = 0 := congrArg (fun z : ℝ≥0 ↦ (z : ℝ)) he
    nlinarith [sq_abs a, abs_nonneg a]
  have hc : gaussianReal (a*x) ⟨1-a^2, by nlinarith [sq_abs a, abs_nonneg a]⟩ ≪
      gaussianReal 0 1 := (gaussianReal_absolutelyContinuous (a*x) hv).trans
    (gaussianReal_absolutelyContinuous' 0 (by norm_num))
  have hn' : ∀ᵐ z ∂(gaussianReal 0 1).map (fun y : ℝ ↦ a*x + Real.sqrt (1-a^2)*y),
      0 ≤ f z := hLaw.map_eq.symm ▸ hc.ae_le hn
  exact lt_of_le_of_ne (integral_nonneg_of_ae (ae_of_ae_map hLaw.aemeasurable hn'))
    (Ne.symm hh)

/-- The original standard coordinate is centered against every actual dual test. -/
theorem centered_standard (L : StrongDual ℝ ℝ) :
    (∫ x, L x ∂gaussianReal 0 1) = 0 := by
  have hi : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by norm_num)).integrable (by norm_num)
  rw [L.integral_comp_id_comm hi, integral_id_gaussianReal, map_zero]

/-- The actual copied-average L² operator is positivity improving on one Gaussian coordinate.
No section-integrability premise is supplied: it is derived by the existing Fubini theorem. -/
theorem lpOperator_pos (a : ℝ) (ha : |a| < 1) (f : Lp ℝ 2 (gaussianReal 0 1))
    (hn : 0 ≤ᵐ[gaussianReal 0 1] f) (hz : ¬ f =ᵐ[gaussianReal 0 1] 0) :
    ∀ᵐ x ∂gaussianReal 0 1,
      0 < PAM.GaussianCopyLaw.lpOperator (gaussianReal 0 1) centered_standard a ha.le
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) f x := by
  filter_upwards [PAM.GaussianCopyLaw.lpOperator_ae_eq (gaussianReal 0 1)
    centered_standard a ha.le (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) f,
    PAM.GaussianCopyLaw.integrable_sections (gaussianReal 0 1) centered_standard a ha.le f]
      with x hx hi
  rw [hx]
  exact integral_section_pos a x ha f (Lp.stronglyMeasurable f).measurable hn hz hi

end BCCK.GaussianMehlerPositivity
