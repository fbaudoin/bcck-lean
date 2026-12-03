module

public import BCCK.OriginalSpectralGamma

/-! # Universal continuous cutoffs for the unbounded original inverse multiplier

One scalar cutoff sequence is used for every original vector. Its actual CFC
images are complex-linear operators; no vector-dependent inverse linearity is assumed.
-/

@[expose] public section
open Filter Set
open scoped Topology
noncomputable section
namespace BCCK.InverseSpectralCutoff
open HeatResolventRangeCalculus GeneratorScalarMeasure

/-- A strictly positive denominator, including both endpoints of the resolvent interval. -/
theorem denominator_pos (n : ℕ) (ρ : Coordinate) :
    0 < 1 - (ρ : ℝ) + ((n : ℝ) + 1)⁻¹ :=
  add_pos_of_nonneg_of_pos (sub_nonneg.mpr ρ.property.2) (inv_pos.mpr (by positivity))

/-- A universal actual continuous inverse cutoff, independent of the original input vector. -/
def cutoff (γ : ℝ) (hγ : 0 < γ) (n : ℕ) : C(Coordinate, ℝ) where
  toFun ρ := ((ρ : ℝ) / (1 - (ρ : ℝ) + ((n : ℝ) + 1)⁻¹)) ^ γ
  continuous_toFun := (continuous_subtype_val.div
    ((continuous_const.sub continuous_subtype_val).add continuous_const)
    (fun ρ ↦ (denominator_pos n ρ).ne')).rpow_const (fun _ ↦ Or.inr hγ.le)

/-- The universal cutoffs are nonnegative at every actual spectral coordinate. -/
theorem cutoff_nonneg (γ : ℝ) (hγ : 0 < γ) (n : ℕ) (ρ : Coordinate) :
    0 ≤ cutoff γ hγ n ρ := Real.rpow_nonneg (div_nonneg ρ.property.1
      (denominator_pos n ρ).le) γ

/-- Off the singular endpoint, every cutoff is bounded by the true inverse multiplier. -/
theorem cutoff_le_inverse (γ : ℝ) (hγ : 0 < γ) (n : ℕ) (ρ : Coordinate)
    (hρ0 : (ρ : ℝ) ≠ 0) (hρ1 : (ρ : ℝ) ≠ 1) :
    cutoff γ hγ n ρ ≤ parameter ρ ^ (-γ) := by
  have hpos : 0 < (ρ : ℝ) := lt_of_le_of_ne ρ.property.1 (Ne.symm hρ0)
  have hlt : (ρ : ℝ) < 1 := lt_of_le_of_ne ρ.property.2 hρ1
  have he : (ρ : ℝ) / (1 - (ρ : ℝ)) = (parameter ρ)⁻¹ := by
    rw [parameter, ite_eq_right hρ0]
    field_simp
  change ((ρ : ℝ) / (1 - (ρ : ℝ) + ((n : ℝ) + 1)⁻¹)) ^ γ ≤ _
  rw [Real.rpow_neg (parameter_nonneg ρ), ← Real.inv_rpow (parameter_nonneg ρ), ← he]
  apply Real.rpow_le_rpow (div_nonneg ρ.property.1 (denominator_pos n ρ).le) _ hγ.le
  exact div_le_div_of_nonneg_left ρ.property.1 (sub_pos.mpr hlt)
    (le_add_of_nonneg_right (inv_nonneg.mpr (by positivity)))

/-- The same universal scalar sequence converges to the genuine inverse away from the endpoints. -/
theorem cutoff_tendsto (γ : ℝ) (hγ : 0 < γ) (ρ : Coordinate)
    (hρ0 : (ρ : ℝ) ≠ 0) (hρ1 : (ρ : ℝ) ≠ 1) :
    Tendsto (fun n ↦ cutoff γ hγ n ρ) atTop (𝓝 (parameter ρ ^ (-γ))) := by
  have hd : Tendsto (fun n : ℕ ↦ 1 - (ρ : ℝ) + ((n : ℝ) + 1)⁻¹)
      atTop (𝓝 (1 - (ρ : ℝ))) := by
    simpa only [add_zero] using tendsto_const_nhds.add ResolventZeroAtom.inverse_index_tendsto_zero
  have hr := ((tendsto_const_nhds (x := (ρ : ℝ))).div hd (sub_ne_zero.mpr (Ne.symm hρ1))).rpow_const
    (Or.inr hγ.le)
  have he : (ρ : ℝ) / (1 - (ρ : ℝ)) = (parameter ρ)⁻¹ := by
    rw [parameter, ite_eq_right hρ0]
    field_simp
  rw [he, Real.inv_rpow (parameter_nonneg ρ), ← Real.rpow_neg (parameter_nonneg ρ)] at hr
  exact hr

end BCCK.InverseSpectralCutoff
