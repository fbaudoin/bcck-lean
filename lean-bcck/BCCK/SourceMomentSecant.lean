module
public import BCCK.MomentRateConvexity

/-! # The source Hölder interpolation and its exact logarithmic secant -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section

namespace BCCK.SourceMomentSecant
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

/-- The source Hölder step at all real orders (1<p<r), with a.e. nonnegativity. -/
theorem moment_interpolation (X : Ω → ℝ) (hX : Measurable X) (hn : 0 ≤ᵐ[P] X)
    {p r : ℝ} (hp : 1 < p) (hpr : p < r) (hi₁ : Integrable X P)
    (hir : Integrable (fun ω ↦ X ω ^ r) P) :
    (∫ ω, X ω ^ p ∂P) ≤ (∫ ω, X ω ∂P) ^ ((r-p)/(r-1)) *
      (∫ ω, X ω ^ r ∂P) ^ ((p-1)/(r-1)) := by
  let Y : Ω → ℝ := fun ω ↦ max 0 (X ω)
  have hY : Y =ᵐ[P] X := hn.mono fun _ h ↦ max_eq_right h
  have hYr (s : ℝ) : (fun ω ↦ Y ω ^ s) =ᵐ[P] fun ω ↦ X ω ^ s :=
    hY.mono fun _ h ↦ congrArg (· ^ s) h
  have hr : 1 < r := hp.trans hpr
  let a := (r-p)/(r-1)
  let b := (p-1)/(r-1)
  have ha : 0 < a := div_pos (sub_pos.mpr hpr) (sub_pos.mpr hr)
  have hb : 0 < b := div_pos (sub_pos.mpr hp) (sub_pos.mpr hr)
  have hab : a+b=1 := by dsimp [a,b]; field_simp; ring
  have hp' : a*1+b*r=p := by dsimp [a,b]; field_simp; ring
  have hi : Integrable (fun ω ↦ Y ω ^ (1:ℝ)) P := by
    simpa only [Real.rpow_one] using hi₁.congr hY.symm
  have h := PAM.LogMomentConvexity.moment_interpolation (measurable_const.max hX)
    (fun _ ↦ le_max_left _ _) zero_lt_one (zero_lt_one.trans hr)
    ha hb hab hi (hir.congr (hYr r).symm)
  change (∫ ω, Y ω ^ (a*1+b*r) ∂P) ≤ (∫ ω, Y ω ^ (1:ℝ) ∂P) ^ a *
    (∫ ω, Y ω ^ r ∂P) ^ b at h
  simp only [hp', Real.rpow_one] at h
  rw [integral_congr_ae (hYr p), integral_congr_ae (hYr r), integral_congr_ae hY] at h
  exact h

/-- Take the three original real-time logarithmic limits in the source Hölder inequality. -/
theorem taking_rates (X : ℝ → Ω → ℝ) (hX : ∀ t, Measurable (X t))
    (hn : ∀ t > 0, 0 ≤ᵐ[P] X t) {p r : ℝ} (hp : 1 < p) (hpr : p < r)
    (hi₁ : ∀ t > 0, Integrable (X t) P)
    (hir : ∀ t > 0, Integrable (fun ω ↦ X t ω ^ r) P)
    (hpositive : ∀ t > 0, (0 < ∫ ω, X t ω ∂P) ∧
      (0 < ∫ ω, X t ω ^ p ∂P) ∧ (0 < ∫ ω, X t ω ^ r ∂P))
    (lambdaP lambdaR : ℝ)
    (h₁ : Tendsto (fun t ↦ Real.log (∫ ω, X t ω ∂P)/t) atTop (𝓝 0))
    (hp' : Tendsto (fun t ↦ Real.log (∫ ω, X t ω ^ p ∂P)/t) atTop (𝓝 lambdaP))
    (hr' : Tendsto (fun t ↦ Real.log (∫ ω, X t ω ^ r ∂P)/t) atTop (𝓝 lambdaR)) :
    lambdaP ≤ (p-1)*lambdaR/(r-1) := by
  let a := (r-p)/(r-1)
  let b := (p-1)/(r-1)
  have hlim := (h₁.const_mul a).add (hr'.const_mul b)
  have hle : lambdaP ≤ a*0+b*lambdaR := by
    apply le_of_tendsto_of_tendsto hp' hlim
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    obtain ⟨hpos₁,hposp,hposr⟩ := hpositive t ht
    have hinterp := moment_interpolation P (X t) (hX t) (hn t ht) hp hpr (hi₁ t ht) (hir t ht)
    have hlog := Real.log_le_log hposp hinterp
    change Real.log (∫ ω, X t ω ^ p ∂P) ≤
      Real.log ((∫ ω, X t ω ∂P)^a * (∫ ω, X t ω ^ r ∂P)^b) at hlog
    rw [Real.log_mul (Real.rpow_pos_of_pos hpos₁ _).ne' (Real.rpow_pos_of_pos hposr _).ne',
      Real.log_rpow hpos₁, Real.log_rpow hposr] at hlog
    simpa only [add_div,mul_div_assoc] using div_le_div_of_nonneg_right hlog ht.le
  convert hle using 1
  dsimp only [a,b]
  ring

end BCCK.SourceMomentSecant
