module
public import BCCK.RieszNoiseDilation
public import BCCK.WhiteProductNoise
public import BCCK.NestedL2Sections
public import BCCK.ScaledProductMeasure

/-! # Exact original white scalar spacetime representatives under dilation -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section

namespace BCCK.WhiteOneSlotDilation
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (S : X ≃ᵐ X) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
  (hm : μ = ENNReal.ofReal b • μ.map S)
local notation "dt" => TemporalNoise.timeMeasure
local notation "ν" => Measure.prod dt μ
local notation "A" => MeasurableEquiv.mulLeft₀ a ha.ne'
local notation "V" => WhiteNoiseSpace.Space μ
local notation "B" => WhiteProductNoise.equivalence μ
local notation "J" => RieszNoiseDilation.whiteSpatial μ S b hb hm
local notation "E" => SpacetimeNoiseDilation.isometry a ha J

/-- The exact original coordinate dilation acts on both time and space. -/
def coordinates : (ℝ × X) ≃ᵐ (ℝ × X) := MeasurableEquiv.prodCongr A S

local notation "C" => coordinates S a ha
local notation "Cinv" => MeasurableEquiv.symm C
local notation "Ainv" => MeasurableEquiv.symm A

include hm in
/-- The original scalar time-space control measure transforms by the exact product factor. -/
theorem map_measure : Measure.map Cinv ν = ENNReal.ofReal (a*b) • ν := by
  rw [ENNReal.ofReal_mul ha.le]
  exact ScaledProductMeasure.prod dt μ A S (ENNReal.ofReal a) (ENNReal.ofReal b)
    (TemporalNoiseDilation.pushforward a ha) (MeasuredHeatDilation.inverse_map μ S b hm)

/-- The actual original isometry reads as a literal normalized one-slot scalar pullback. -/
theorem ae_read (f : V) :
    ((B (E f) : Lp ℝ 2 ν) : ℝ × X → ℝ) =ᵐ[ν]
      fun q ↦ (Real.sqrt (a*b))⁻¹ * B f (Cinv q) := by
  have hC : Measurable (fun q ↦ (Real.sqrt (a*b))⁻¹ * (B f : ℝ × X → ℝ) (Cinv q)) :=
    measurable_const.mul ((Lp.stronglyMeasurable (B f)).measurable.comp (MeasurableEquiv.measurable Cinv))
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun (Lp.stronglyMeasurable (B (E f))).measurable hC)).mpr
  have hQT : QuasiMeasurePreserving Ainv dt dt :=
    ⟨MeasurableEquiv.measurable Ainv, by
      rw [TemporalNoiseDilation.pushforward a ha]
      exact Measure.smul_absolutelyContinuous⟩
  have hQS : QuasiMeasurePreserving S.symm μ μ :=
    ⟨S.symm.measurable, by
      rw [MeasuredHeatDilation.inverse_map μ S b hm]
      exact Measure.smul_absolutelyContinuous⟩
  have hL := NestedL2Sections.embedding_sections dt μ (E f)
  have hR := hQT.ae (NestedL2Sections.embedding_sections dt μ f)
  have hE := SpacetimeNoiseDilation.isometry_ae a ha J f
  filter_upwards [hL,hR,hE] with t hL hR hE
  let u := f (a⁻¹*t)
  have ht : (Ainv : ℝ → ℝ) t = a⁻¹*t := rfl
  change E f t = (Real.sqrt a)⁻¹ • J u at hE
  have hsec : (fun x ↦ B f (Ainv t,x)) =ᵐ[μ] (u : X → ℝ) := by
    rw [ht] at hR ⊢
    exact hR
  have hscale := Lp.coeFn_smul (Real.sqrt a)⁻¹ (J u)
  have hspace := RieszNoiseDilation.whiteSpatial_ae μ S b hb hm u
  filter_upwards [hL,hQS.ae_eq_comp hsec,hscale,hspace] with x hL hR hscale hspace
  change B (E f) (t,x) = (Real.sqrt (a*b))⁻¹ * B f (Ainv t,S.symm x)
  change B (E f) (t,x) = E f t x at hL
  rw [hL, hE, hscale]
  change (Real.sqrt a)⁻¹ * J u x = (Real.sqrt (a*b))⁻¹ * B f (Ainv t,S.symm x)
  change B f (Ainv t,S.symm x) = u (S.symm x) at hR
  rw [hspace, hR, Real.sqrt_mul ha.le, mul_inv]
  ring

end BCCK.WhiteOneSlotDilation
