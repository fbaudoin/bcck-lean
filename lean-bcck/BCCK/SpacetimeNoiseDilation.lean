module
public import BCCK.TemporalNoiseDilation
public import BCCK.IsonormalTimeTransport

/-! # Space and time scaling of the given isonormal noise -/

@[expose] public section
open MeasureTheory
noncomputable section

namespace BCCK.SpacetimeNoiseDilation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "dt" => TemporalNoise.timeMeasure
local notation "V" => TemporalNoise.Space H

/-- The supplied exact spatial isometry acts pointwise on original time classes. -/
def spatial (J : H →ₗᵢ[ℝ] H) : V →ₗᵢ[ℝ] V where
  toLinearMap := J.toContinuousLinearMap.compLpₗ 2 dt
  norm_map' f := by
    change ‖J.toContinuousLinearMap.compLp f‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable f)
    filter_upwards [J.toContinuousLinearMap.coeFn_compLp f] with t ht
    rw [ht]
    exact J.norm_map (f t)

/-- Joint transport uses the actual time change and the actual spatial isometry. -/
def isometry (a : ℝ) (ha : 0 < a) (J : H →ₗᵢ[ℝ] H) : V →ₗᵢ[ℝ] V :=
  (spatial J).comp (TemporalNoiseDilation.isometry a ha)

/-- The lifted transport reads exactly as the normalized spacetime pullback. -/
theorem isometry_ae (a : ℝ) (ha : 0 < a) (J : H →ₗᵢ[ℝ] H) (f : V) :
    isometry a ha J f =ᵐ[dt] fun t ↦ (Real.sqrt a)⁻¹ • J (f (a⁻¹*t)) := by
  let g := TemporalNoiseDilation.isometry a ha f
  change J.toContinuousLinearMap.compLp g =ᵐ[dt] _
  filter_upwards [J.toContinuousLinearMap.coeFn_compLp g,
    TemporalNoiseDilation.isometry_ae a ha f] with t ht hs
  change g t = _ at hs
  rw [ht, hs]
  exact J.map_smul _ _

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (D : IsonormalData.Data H Ω P)

/-- Every jointly indexed observation of the transported given noise has its original law. -/
theorem noise_law (a : ℝ) (ha : 0 < a) (J : H →ₗᵢ[ℝ] H) :
    P.map (fun ω f ↦ D.W (isometry a ha J f) ω) = P.map (fun ω f ↦ D.W f ω) :=
  IsonormalTimeTransport.law D (isometry a ha J)

end BCCK.SpacetimeNoiseDilation
