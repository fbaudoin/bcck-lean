module
public import BCCK.GasketHeatEvaluation
public import BCCK.FormHeatDilation
public import BCCK.PointwiseHeatScaling

/-! # All-integer isometries and form-domain equivalences of the original gasket -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped Topology ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketFormDilation
open GasketDilationSpace GasketNormalizedMeasure GasketRegularDirichletForm

local notation "μ" => normalized
local notation "H" => Lp ℝ (2:ℝ≥0∞) normalized
local notation "D" => GasketEnergyHilbert.Domain
local notation "j" => GasketEnergyHilbert.inclusion
local notation "E" => GasketInfiniteEnergy.energy
local instance : Measure.IsOpenPosMeasure μ := GasketInfiniteEnergyDomain.openPos

theorem mass_pos (n : ℤ) : 0 < (3:ℝ)^n := zpow_pos (by norm_num) _

/-- The exact inverse-Jacobian square-root normalization. -/
def amplitude (n : ℤ) : ℝ := (Real.sqrt ((3:ℝ)^n))⁻¹

/-- Actual normalized pullback on the original normalized (L^2) space. -/
abbrev isometry (n : ℤ) : H →ₗᵢ[ℝ] H :=
  PointwiseHeatScaling.pullback μ (dilation n) ((3:ℝ)^n) (mass_pos n) (dilation_measure n)

theorem symm_dilation (n : ℤ) (x : Space) : (dilation n).symm x = dilation (-n) x := rfl

theorem isometry_ae (n : ℤ) (f : H) :
    (isometry n f : Space → ℝ) =ᵐ[μ] fun x ↦ amplitude n * f (dilation (-n) x) := by
  simpa only [amplitude, ENNReal.toReal_ofReal (mass_pos n).le, smul_eq_mul, symm_dilation]
    using ScaledMeasureL2.isometry_ae μ (dilation n) (ENNReal.ofReal ((3:ℝ)^n))
      (MeasuredHeatDilation.inverse_map μ (dilation n) ((3:ℝ)^n) (dilation_measure n))
      ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr (mass_pos n)).ne' f

/-- Pulling back an almost-everywhere statement is valid for either sign of dilation. -/
theorem quasi_inverse (n : ℤ) : QuasiMeasurePreserving (dilation (-n)) μ μ := by
  refine ⟨(dilation (-n)).measurable,?_⟩
  have hfun : (dilation (-n) : Space → Space) = (dilation n).symm :=
    funext fun x ↦ (symm_dilation n x).symm
  rw [hfun, MeasuredHeatDilation.inverse_map μ (dilation n) ((3:ℝ)^n) (dilation_measure n)]
  exact Measure.smul_absolutelyContinuous

theorem amplitude_inverse (n : ℤ) : amplitude (-n) * amplitude n = 1 := by
  have hpos := mass_pos n
  have hp : Real.sqrt ((3:ℝ)^(-n)) * Real.sqrt ((3:ℝ)^n) = 1 := by
    rw [← Real.sqrt_mul (mass_pos (-n)).le, ← zpow_add₀ (by norm_num : (3:ℝ) ≠ 0),
      neg_add_cancel, zpow_zero, Real.sqrt_one]
  rw [amplitude, amplitude, ← mul_inv, hp, inv_one]

theorem isometry_inverse (n : ℤ) (f : H) : isometry (-n) (isometry n f) = f := by
  apply Lp.ext
  filter_upwards [isometry_ae (-n) (isometry n f), (quasi_inverse (-n)).ae (isometry_ae n f)]
    with x hx hy
  rw [hx]
  change isometry n f (dilation (-(-n)) x) =
    amplitude n * f (dilation (-n) (dilation (-(-n)) x)) at hy
  rw [hy, ← mul_assoc, amplitude_inverse, one_mul, ← symm_dilation]
  exact congrArg (fun z : Space ↦ f z) (by rw [neg_neg, MeasurableEquiv.symm_apply_apply])

/-- A genuine onto isometry on the actual normalized space. -/
abbrev isometryEquiv (n : ℤ) : H ≃ₗᵢ[ℝ] H :=
  LinearIsometryEquiv.ofSurjective (isometry n) (fun f ↦
    ⟨isometry (-n) f, by simpa only [neg_neg] using isometry_inverse (-n) f⟩)

private theorem continuous_values (u : D) : Continuous (values u) :=
  (GasketInfiniteEnergyDomain.representative_spec (GasketEnergyHilbert.toSubmodule u)).choose_spec.1

private theorem finite_values (u : D) : E (values u) < ∞ :=
  (GasketInfiniteEnergyDomain.representative_spec (GasketEnergyHilbert.toSubmodule u)).choose_spec.2.1

private theorem values_ae (u : D) : (j u : Space → ℝ) =ᵐ[μ] values u :=
  GasketHeatEvaluation.linearEval_ae u

/-- The exact continuous profile of the normalized pullback of a domain vector. -/
def scaledValues (n : ℤ) (u : D) : Space → ℝ :=
  amplitude n • (values u ∘ dilation (-n))

theorem scaledValues_continuous (n : ℤ) (u : D) : Continuous (scaledValues n u) :=
  continuous_const.smul ((continuous_values u).comp
    (GasketInfinitePaths.lipschitz_dilation (-n)).continuous)

theorem scaledValues_ae (n : ℤ) (u : D) :
    (isometry n (j u) : Space → ℝ) =ᵐ[μ] scaledValues n u := by
  apply (isometry_ae n (j u)).trans
  exact ((quasi_inverse n).ae (values_ae u)).mono fun _ h ↦
    congrArg (amplitude n * ·) h

theorem scaledValues_finite (n : ℤ) (u : D) : E (scaledValues n u) < ∞ := by
  rw [scaledValues, GasketInfiniteEnergyQuadratic.energy_smul, GasketInfiniteEnergy.energy_dilation]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (finite_values u))

theorem scaled_mem (n : ℤ) (u : D) :
    isometry n (j u) ∈ GasketEnergyLinearDomain.submodule := by
  have hae := scaledValues_ae n u
  have hmem : MemLp (isometry n (j u) : Space → ℝ) 2 μ := Lp.memLp _
  have hm : MemLp (scaledValues n u) 2 μ := (memLp_congr_ae hae).mp hmem
  have he : hm.toLp (scaledValues n u) = isometry n (j u) :=
    Lp.ext (hm.coeFn_toLp.trans hae.symm)
  exact ⟨scaledValues n u, hm, scaledValues_continuous n u, scaledValues_finite n u, he⟩

/-- The normalized profile as a vector of the original form Hilbert space. -/
def domainImage (n : ℤ) (u : D) : D :=
  (⟨isometry n (j u), scaled_mem n u⟩ : GasketEnergyLinearDomain.submodule)

theorem ambient_domainImage (n : ℤ) (u : D) :
    j (domainImage n u) = isometry n (j u) := rfl

/-- The normalized (L^2) isometry sends this original form domain to itself. -/
def formMap (n : ℤ) : D →ₗ[ℝ] D where
  toFun := domainImage n
  map_add' u v := GasketEnergyHilbert.inclusion_injective (by
    rw [ambient_domainImage, map_add, map_add, map_add, ambient_domainImage, ambient_domainImage])
  map_smul' c u := GasketEnergyHilbert.inclusion_injective (by
    change j (domainImage n (c • u)) = j (c • domainImage n u)
    rw [ambient_domainImage, map_smul, map_smul, map_smul, ambient_domainImage])

theorem ambient_formMap (n : ℤ) (u : D) : j (formMap n u) = isometry n (j u) := rfl

theorem formMap_inverse (n : ℤ) (u : D) : formMap (-n) (formMap n u) = u := by
  apply GasketEnergyHilbert.inclusion_injective
  rw [ambient_formMap, ambient_formMap, isometry_inverse]

/-- The genuine form-domain equivalence, with inverse the opposite dilation. -/
def formEquiv (n : ℤ) : D ≃ₗ[ℝ] D where
  toLinearMap := formMap n
  invFun := formMap (-n)
  left_inv := formMap_inverse n
  right_inv u := by
    change formMap n (formMap (-n) u) = u
    simpa only [neg_neg] using formMap_inverse (-n) u

theorem ambient_formEquiv (n : ℤ) (u : D) :
    j (formEquiv n u) = isometryEquiv n (j u) := rfl

theorem values_formMap (n : ℤ) (u : D) : values (formMap n u) = scaledValues n u := by
  have h := values_ae (formMap n u)
  rw [ambient_formMap] at h
  exact Measure.eq_of_ae_eq (h.symm.trans (scaledValues_ae n u))
    (continuous_values _) (scaledValues_continuous n u)

theorem values_formEquiv (n : ℤ) (u : D) : values (formEquiv n u) = scaledValues n u :=
  values_formMap n u

theorem amplitude_sq (n : ℤ) : amplitude n ^ 2 = ((3:ℝ)^n)⁻¹ := by
  rw [amplitude, inv_pow, Real.sq_sqrt (mass_pos n).le]

/-- The normalized pullback scales the original quadratic energy by (5^{-n}). -/
theorem energy_formEquiv (n : ℤ) (u : D) :
    ClosedFormAssociation.energy j (formEquiv n u) (formEquiv n u) =
      (5:ℝ)^(-n) * ClosedFormAssociation.energy j u u := by
  rw [GasketRegularDirichletForm.diagonal, GasketRegularDirichletForm.diagonal,
    values_formEquiv, scaledValues, GasketInfiniteEnergyQuadratic.energy_smul,
    GasketInfiniteEnergy.energy_dilation, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (zpow_nonneg (by norm_num) _),
    ← mul_assoc, amplitude_sq, ← zpow_neg (3:ℝ) n, ← mul_zpow]
  norm_num

end BCCK.GasketFormDilation
