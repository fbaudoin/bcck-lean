module
public import BCCK.GasketPhysicalCellEnergy
public import BCCK.GasketUnitCellMass

/-! # Local (L^2) and energy control of point values on physical gasket cells -/

@[expose] public section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketPhysicalCellEvaluation
open GasketDilationSpace GasketAddresses GasketSpatialCovers GasketCellGluing
open GasketGlobalHarmonicWeight GasketUnitCellPartition GasketUnitCellMass
open GasketNormalizedMeasure GasketPhysicalCellEnergy GasketContinuousEnergy

local notation "μ" => normalized

theorem cell_oscillation (f : C(Space,ℝ)) (n : ℕ) (v : Words n)
    (hf : formEnergy (restriction f n v) < ∞) (y z : Compact) :
    |f (unitCell n v y)-f (unitCell n v z)| ≤ 2 * Real.sqrt (formEnergy (restriction f n v)).toReal := by
  let g := restriction f n v
  have hy := value_bound g hf y
  have hz := value_bound g hf z
  change |g y-g z| ≤ _
  have hh : |g y-g z| ≤ |g y-g (corner 0)| + |g z-g (corner 0)| := by
    simpa only [sub_sub_sub_cancel_right] using (abs_sub (g y-g (corner 0)) (g z-g (corner 0)))
  linarith [hh,hy,hz]

/-- A uniform oscillation bound and positive cell mass give a pointwise square estimate. -/
theorem evaluation_sq_of_oscillation (f : C(Space,ℝ)) (hf : MemLp f 2 μ)
    (X : Set Space) (hX : MeasurableSet X) (hfin : μ X ≠ ∞)
    (b : ℝ) (hb : 0 < b) (hmass : b ≤ (μ).real X)
    (a A : ℝ) (hnon : 0 ≤ A) (hosc : ∀ y ∈ X, |a-f y| ≤ 2*Real.sqrt A) :
    a^2 ≤ (2/b)*(∫ y in X, f y^2 ∂μ) + 8*A := by
  let q := a^2
  have hm : 0 < (μ).real X := hb.trans_le hmass
  have hP (y : Space) (hy : y ∈ X) : q ≤ 2 * f y^2 + 8*A := by
    have hh := hosc y hy
    have hs := (sq_le_sq₀ (abs_nonneg _) (by positivity :
      0 ≤ 2 * Real.sqrt A)).mpr hh
    rw [sq_abs,mul_pow,Real.sq_sqrt hnon] at hs
    change a^2 ≤ _
    nlinarith [sq_nonneg (a-2*f y)]
  have hInt : IntegrableOn (fun y : Space ↦ f y^2) X μ := hf.integrable_sq.integrableOn
  have hR : IntegrableOn (fun y : Space ↦ 2 * f y^2 + 8*A) X μ :=
    (hInt.const_mul 2).add (integrableOn_const hfin)
  have h := setIntegral_mono_on (integrableOn_const (C := q) hfin) hR hX hP
  rw [setIntegral_const,smul_eq_mul,integral_add (hInt.const_mul 2) (integrableOn_const hfin),
    integral_const_mul,setIntegral_const,smul_eq_mul] at h
  have hI : 0 ≤ ∫ y in X, f y^2 ∂μ := integral_nonneg (fun _ ↦ sq_nonneg _)
  have h' : q - 8*A ≤ 2*(∫ y in X, f y^2 ∂μ)/(μ).real X := by
    apply (le_div_iff₀ hm).mpr
    linarith
  have h'' : 2*(∫ y in X, f y^2 ∂μ)/(μ).real X ≤ (2/b)*(∫ y in X, f y^2 ∂μ) := by
    calc
      2*(∫ y in X, f y^2 ∂μ)/(μ).real X = (∫ y in X, f y^2 ∂μ)*(2/(μ).real X) := by ring
      _ ≤ (∫ y in X, f y^2 ∂μ)*(2/b) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left zero_le_two hb hmass) hI
      _ = (2/b)*(∫ y in X, f y^2 ∂μ) := mul_comm _ _
  change q ≤ _
  linarith

/-- A pointwise square is controlled by actual cell energy and the cell's own normalized (L^2) integral. -/
theorem unit_evaluation_sq :
    ∃ c : ℝ, 0 < c ∧ ∀ (f : C(Space,ℝ)), MemLp f 2 μ →
      ∀ (n : ℕ) (v : Words n), formEnergy (restriction f n v) < ∞ → ∀ z : Compact,
      (f (unitCell n v z))^2 ≤ c*(∫ y in cellSet n v, f y^2 ∂μ) +
        8*(formEnergy (restriction f n v)).toReal := by
  obtain ⟨b,hb,hmass⟩ := real_mass_lower
  obtain ⟨C,_,hCt,hCmass⟩ := unit_mass_bounds
  refine ⟨2/b,div_pos two_pos hb,fun f hf n v hE z ↦ ?_⟩
  apply evaluation_sq_of_oscillation f hf _ (measurable_cellSet n v)
    ((hCmass n v).2.trans_lt hCt).ne b hb (hmass n v) _ _ ENNReal.toReal_nonneg
  rintro _ ⟨w,rfl⟩
  exact cell_oscillation f n v hE z w

end BCCK.GasketPhysicalCellEvaluation
