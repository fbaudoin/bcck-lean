module

public import PAM.MellinPowerIntegral

/-! # Exact convolution of two positive-time powers -/

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace BCCK.PowerConvolution

/-- The finite-time power convolution with its exact beta factor. -/
theorem integral (a b T : ℝ) (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) :
    (∫ s in Ioo (0:ℝ) T, s^(a-1) * (T-s)^(b-1)) =
      T^(a+b-1) * (Real.Gamma a * Real.Gamma b / Real.Gamma (a+b)) := by
  have hImage : (fun v : ℝ ↦ T*v) '' Ioo 0 1 = Ioo 0 T := by
    ext s
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨mul_pos hT hv.1, (mul_lt_mul_of_pos_left hv.2 hT).trans_eq (mul_one T)⟩
    · intro hs
      refine ⟨s/T, ⟨div_pos hs.1 hT, (div_lt_one hT).mpr hs.2⟩, ?_⟩
      change T * (s/T) = s
      rw [mul_comm, div_mul_cancel₀ _ hT.ne']
  have hd (v : ℝ) (_hv : v ∈ Ioo (0:ℝ) 1) :
      HasDerivWithinAt (fun z ↦ T*z) T (Ioo 0 1) v := by
    simpa only [mul_one, id_eq] using ((hasDerivAt_id v).const_mul T).hasDerivWithinAt
  have hInj : InjOn (fun v : ℝ ↦ T*v) (Ioo 0 1) := fun v _ w _ h ↦
    mul_left_cancel₀ hT.ne' h
  rw [← hImage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hInj,
    ← PAM.MellinPowerIntegral.beta_identity a b ha hb, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  simp only [smul_eq_mul, abs_of_pos hT]
  rw [show T-T*v = T*(1-v) by ring,
    Real.mul_rpow hT.le hv.1.le, Real.mul_rpow hT.le (sub_nonneg.mpr hv.2.le),
    show a+b-1 = (1:ℝ)+(a-1)+(b-1) by ring,
    Real.rpow_add hT, Real.rpow_add hT, Real.rpow_one]
  ring

/-- The two endpoint singularities are genuinely Lebesgue integrable. -/
theorem integrable (a b T : ℝ) (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) :
    IntegrableOn (fun s : ℝ ↦ s^(a-1) * (T-s)^(b-1)) (Ioo 0 T) := by
  by_contra h
  have he := integral a b T ha hb hT
  rw [integral_undef h] at he
  exact (mul_pos (Real.rpow_pos_of_pos hT _)
    (div_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))
      (Real.Gamma_pos_of_pos (add_pos ha hb)))).ne' he.symm

end BCCK.PowerConvolution
