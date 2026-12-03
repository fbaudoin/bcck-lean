module

public import BCCK.NestedL2Sections
public import PAM.ProductAverage
public import PAM.L2BochnerIntegral

/-! # Literal section averages of actual Bochner integrals of L² classes -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace BCCK.BochnerL2Sections

variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
  (ν : Measure A) [IsProbabilityMeasure ν] (μ : Measure X) [SigmaFinite μ]
  (F : A → Lp ℝ 2 μ) (f : A × X → ℝ)
  (hrep : ∀ᵐ a ∂ν, F a =ᵐ[μ] fun x ↦ f (a,x))

include hrep in
theorem memLp_product (hm : Measurable f) (C : ℝ) (hC : ∀ᵐ a ∂ν, ‖F a‖ ≤ C) :
    MemLp f 2 (ν.prod μ) := by
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  refine ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  change (∫⁻ q, ‖f q ^ 2‖ₑ ∂ν.prod μ) < ∞
  simp only [Real.enorm_eq_ofReal_abs, abs_sq]
  rw [lintegral_prod _ ((hm.pow_const 2).ennreal_ofReal).aemeasurable]
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C ^ 2))
  calc
    _ ≤ ∫⁻ a, ENNReal.ofReal (C ^ 2) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hrep,hC] with a ha hb
      have hi := ((Lp.memLp (F a)).ae_eq ha).integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ ↦ sq_nonneg _))]
      have he : (∫ x, f (a,x) ^ 2 ∂μ) = ‖F a‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
        apply integral_congr_ae
        filter_upwards [ha] with x hx
        rw [hx, pow_two]
      rw [he]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hb 2)
    _ = _ := by simp

include hrep in
theorem average_ae (hF : Integrable F ν) (hSq : MemLp f 2 (ν.prod μ)) :
    (∫ a, F a ∂ν : Lp ℝ 2 μ) =ᵐ[μ] fun x ↦ ∫ a, f (a,x) ∂ν := by
  let g : X × A → ℝ := f ∘ Prod.swap
  have hg : MemLp g 2 (μ.prod ν) :=
    hSq.comp_measurePreserving (Measure.measurePreserving_swap (μ := μ) (ν := ν))
  have havg := PAM.ProductAverage.memLp_average (μ := μ) (ν := ν)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num) hg
  let v : Lp ℝ 2 μ := havg.toLp (fun x ↦ ∫ a, f (a,x) ∂ν)
  have hv : v =ᵐ[μ] fun x ↦ ∫ a, f (a,x) ∂ν := havg.coeFn_toLp
  have hsec : ∀ᵐ x ∂μ, Integrable (fun a ↦ f (a,x)) ν := by
    filter_upwards [NestedL2Sections.raw_inverse_sections μ ν g hg] with x hx
    let u := (NestedL2Equivalence.equivalence μ ν).symm (hg.toLp g) x
    exact (((Lp.memLp u).ae_eq hx.symm).integrable (by norm_num))
  have hpair (Z : Lp ℝ 2 μ) :
      Integrable (fun q : A × X ↦ inner ℝ (Z q.2) (f q)) (ν.prod μ) := by
    have hZ : MemLp (fun q : A × X ↦ Z q.2) 2 (ν.prod μ) :=
      (Lp.memLp Z).comp_measurePreserving measurePreserving_snd
    simpa only [Real.inner_apply] using memLp_one_iff_integrable.mp (hZ.fun_mul (r := 1) hSq)
  exact (PAM.L2BochnerIntegral.integral_eq_of_ae_representatives F (fun a x ↦ f (a,x))
    v hF hrep hsec hv hpair) ▸ hv

end BCCK.BochnerL2Sections
