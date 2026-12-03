module
public import BCCK.MomentRateConvexity

/-! # The original interpolation at real moment orders between one and two -/

@[expose] public section
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

namespace BCCK.LowOrderMomentRate

/-- The interpolation uses only the actual first, second, and intermediate
moments. No high-order moment or integer approximation is required. -/
theorem interpolation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℝ → Ω → ℝ) (hU : ∀ t > 0, Measurable (U t))
    (hpos : ∀ t > 0, 0 ≤ᵐ[P] U t)
    (p : ℝ) (hp : 1 < p) (hp2 : p < 2)
    (hI : ∀ t > 0, ∀ q ∈ ({1, p, 2} : Set ℝ), Integrable (fun ω ↦ U t ω ^ q) P)
    (hM : ∀ t > 0, ∀ q ∈ ({1, p, 2} : Set ℝ), 0 < ∫ ω, U t ω ^ q ∂P)
    (ℓp ℓ₂ : ℝ)
    (hℓ₁ : Tendsto (fun t ↦ Real.log (∫ ω, U t ω ^ (1:ℝ) ∂P) / t) atTop (𝓝 0))
    (hℓp : Tendsto (fun t ↦ Real.log (∫ ω, U t ω ^ p ∂P) / t) atTop (𝓝 ℓp))
    (hℓ₂ : Tendsto (fun t ↦ Real.log (∫ ω, U t ω ^ (2:ℝ) ∂P) / t) atTop (𝓝 ℓ₂)) :
    ℓp ≤ (p - 1) * ℓ₂ := by
  have hlim := ((hℓ₁.const_mul (2-p)).add (hℓ₂.const_mul (p-1)))
  rw [mul_zero, zero_add] at hlim
  apply le_of_tendsto_of_tendsto hℓp hlim
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  let X := fun ω ↦ max 0 (U t ω)
  have hX : Measurable X := measurable_const.max (hU t ht)
  have hX₀ (ω : Ω) : 0 ≤ X ω := le_max_left _ _
  have he (q : ℝ) : (fun ω ↦ X ω ^ q) =ᵐ[P] fun ω ↦ U t ω ^ q := by
    filter_upwards [hpos t ht] with ω hω
    change (0 : ℝ) ≤ U t ω at hω
    change max 0 (U t ω) ^ q = U t ω ^ q
    rw [max_eq_right hω]
  have hq : (2-p)*1+(p-1)*2 = p := by ring
  have hA (q : ℝ) (hq : q ∈ ({1, p, 2} : Set ℝ)) : Integrable (fun ω ↦ X ω ^ q) P :=
    (hI t ht q hq).congr (he q).symm
  have hB (q : ℝ) (hq : q ∈ ({1, p, 2} : Set ℝ)) : 0 < ∫ ω, X ω ^ q ∂P := by
    rw [integral_congr_ae (he q)]
    exact hM t ht q hq
  have h := PAM.LogMomentConvexity.log_moment_interpolation hX hX₀
    (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 2)
    (sub_pos.mpr hp2) (sub_pos.mpr hp) (by ring)
    (hA 1 (by simp)) (hA 2 (by simp))
    (hB 1 (by simp)) (hB 2 (by simp)) (by rw [hq]; exact hB p (by simp))
  rw [hq, integral_congr_ae (he p), integral_congr_ae (he 1), integral_congr_ae (he 2)] at h
  simpa only [add_div, mul_div_assoc] using div_le_div_of_nonneg_right h ht.le

/-- Applying the proved second-moment upper rate yields the exact linear
bound stated in the introduction. -/
theorem upper_of_second (p β C a ℓp ℓ₂ : ℝ) (hp : 1 < p) (hβ : 0 < β)
    (hinterp : ℓp ≤ (p-1)*ℓ₂) (h₂ : ℓ₂ ≤ C*2*(β^2*(2-1))^a) :
    ℓp ≤ 2*C*(p-1)*β^(2*a) := by
  refine hinterp.trans ((mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hp.le)).trans_eq ?_)
  norm_num only [sub_self, show (2:ℝ)-1=1 by norm_num, mul_one]
  rw [← Real.rpow_natCast β 2, ← Real.rpow_mul hβ.le]
  push_cast
  ring

/-- The convex rate already owned by the original solution has the same secant bound. -/
theorem upper_of_convex (ℓ : ℝ → ℝ) (hconvex : ConvexOn ℝ (Ici 1) ℓ)
    (h₁ : ℓ 1 = 0) (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) : ℓ p ≤ (p-1)*ℓ 2 := by
  have he : (2-p)*(1:ℝ)+(p-1)*2 = p := by ring
  have h := hconvex.2 (show (1:ℝ) ∈ Ici 1 from le_rfl) (show (2:ℝ) ∈ Ici 1 by norm_num)
    (sub_nonneg.mpr hp2) (sub_nonneg.mpr hp.le) (by ring)
  change ℓ ((2-p)*1+(p-1)*2) ≤ (2-p)*ℓ 1+(p-1)*ℓ 2 at h
  simpa only [he, h₁, mul_zero, zero_add] using h

end BCCK.LowOrderMomentRate
