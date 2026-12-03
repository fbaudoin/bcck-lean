module
public import BCCK.SampleL2Sections
/-! # Actual sample operators on original physical L² fields

Every genuine bounded operator on original scalar sample L² acts on physical
space-valued fields through the proved canonical sample reassociation. Actual
sample sections and weighted coefficients retain that exact operator, with
its original norm bound. No Gaussian grade projection, predictable invariance,
heat recursion or competitor moment bound is assumed here.
-/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace BCCK.SampleL2Operator
variable {A Ω X : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace X]
  (ν : Measure A) (P : Measure Ω) (μ : Measure X)
  [SigmaFinite ν] [SigmaFinite P] [SigmaFinite μ]
local notation "E" => Lp (Lp ℝ 2 μ) 2 (ν.prod P)
local notation "Ξ" => SampleL2Sections.equivalence ν P μ

/-- The actual canonical action of a scalar sample operator on physical fields. -/
def operator (L : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P) : E →L[ℝ] E :=
  (Ξ).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((L.compLpL 2 (ν.prod μ)).comp (Ξ).toLinearIsometry.toContinuousLinearMap)

/-- Canonical reassociation retains the SAME original scalar sample operator. -/
theorem sample_operator (L : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P) (f : E) :
    Ξ (operator ν P μ L f) = L.compLpL 2 (ν.prod μ) (Ξ f) := by
  exact (Ξ).apply_symm_apply _

/-- Actual product-AE sample sections are the original operator applied to actual sections. -/
theorem sections (L : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P) (f : E) :
    ∀ᵐ q ∂ν.prod μ, Ξ (operator ν P μ L f) q = L (Ξ f q) := by
  rw [sample_operator]
  exact L.coeFn_compLpL (Ξ f)

/-- Genuine physical weighted sections retain scalar weighting under the sample operator. -/
theorem weighted_sections (L : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P) (f : E)
    (c : A × X → ℝ) (v : A × X → Lp ℝ 2 P)
    (hv : ∀ᵐ q ∂ν.prod μ, Ξ f q = c q • v q) :
    ∀ᵐ q ∂ν.prod μ, Ξ (operator ν P μ L f) q = c q • L (v q) := by
  filter_upwards [sections ν P μ L f, hv] with q hq hv
  rw [hq, hv, map_smul]

/-- The actual physical-field operator has at most the original scalar sample norm. -/
theorem norm_operator_le (L : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P) :
    ‖operator ν P μ L‖ ≤ ‖L‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  change ‖(Ξ).symm ((L.compLpL 2 (ν.prod μ)) (Ξ f))‖ ≤ _
  rw [(Ξ).symm.norm_map]
  calc
    _ ≤ ‖L.compLpL 2 (ν.prod μ)‖ * ‖Ξ f‖ := (L.compLpL 2 (ν.prod μ)).le_opNorm _
    _ ≤ ‖L‖ * ‖f‖ := by
      rw [(Ξ).norm_map]
      exact mul_le_mul_of_nonneg_right (L.norm_compLpL_le (p := 2) (μ := ν.prod μ)) (norm_nonneg _)
end BCCK.SampleL2Operator
