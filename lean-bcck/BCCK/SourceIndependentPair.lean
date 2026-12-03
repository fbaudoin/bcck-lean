module

public import BCCK.IndependentProfilePairNorm

/-! # The original finite-volume independent profile assumptions -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

noncomputable section

namespace BCCK.SourceIndependentPair

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
  [MeasurableSpace Ω] (μ : Measure X) [SFinite μ] (P : Measure Ω) [IsProbabilityMeasure P]
  (D : Set X)

local notation "ν" => μ.restrict D

local instance : MeasurableSpace (KernelProfileDecoder.Code ν) := borel _
local instance : BorelSpace (KernelProfileDecoder.Code ν) := ⟨rfl⟩

/-- The original jointly measurable nonnegative profiles have their
independent common law as genuine measurable random profiles on the
restricted finite measure space. -/
structure Profiles (f g : X × Ω → ℝ) : Prop where
  positive_mass : 0 < μ D
  finite_mass : μ D < ∞
  measurable_first : Measurable f
  measurable_second : Measurable g
  first_nonneg : ∀ q : X × Ω, q.1 ∈ D → 0 ≤ f q
  second_nonneg : ∀ q : X × Ω, q.1 ∈ D → 0 ≤ g q
  independent : IndepFun (KernelProfileLaw.profile ν f measurable_first)
    (KernelProfileLaw.profile ν g measurable_second) P
  same_law : IdentDistrib (KernelProfileLaw.profile ν f measurable_first)
    (KernelProfileLaw.profile ν g measurable_second) P P

/-- The integral in the hypothesis is the literal nonnegative spatial integral. -/
def mass (f : X × Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x in D, ENNReal.ofReal (f (x, ω)) ∂μ

omit [MeasurableSpace.CountablyGenerated X] [SFinite μ] [IsProbabilityMeasure P] in
/-- The source Lp assumption entails almost-sure genuine spatial integrability
and identifies the extended mass with the original real integral. -/
theorem regular_mass (f : X × Ω → ℝ) (hf : Measurable f) (hD : MeasurableSet D)
    (hn : ∀ q : X × Ω, q.1 ∈ D → 0 ≤ f q)
    (q : ℝ) (hq : 1 ≤ q) (hM : MemLp (mass μ D f) (ENNReal.ofReal q) P) :
    ∀ᵐ ω ∂P, IntegrableOn (fun x ↦ f (x, ω)) D μ ∧
      mass μ D f ω = ENNReal.ofReal (∫ x in D, f (x, ω) ∂μ) := by
  have hp : 0 < q := zero_lt_one.trans_le hq
  have hp₀ := (ENNReal.ofReal_pos.mpr hp).ne'
  have h := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp₀ ENNReal.ofReal_ne_top
    hM.aestronglyMeasurable).mp hM
  have hE := ae_lt_top' ((hM.aestronglyMeasurable.aemeasurable.pow_const q)) (by
    simpa only [ENNReal.toReal_ofReal hp.le, enorm_eq_self] using h.ne)
  filter_upwards [hE] with ω hω
  have hm : mass μ D f ω < ∞ := lt_top_iff_ne_top.mpr (fun hz ↦ by
    rw [hz, ENNReal.top_rpow_of_pos hp] at hω
    exact lt_irrefl _ hω)
  have hsec : Measurable (fun x ↦ f (x, ω)) := hf.comp (measurable_id.prodMk measurable_const)
  have hnon : ∀ᵐ x ∂ν, 0 ≤ f (x, ω) := (ae_restrict_mem hD).mono (fun x hx ↦ hn (x, ω) hx)
  have hi : Integrable (fun x ↦ f (x, ω)) ν := by
    refine ⟨hsec.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    refine lt_of_eq_of_lt (lintegral_congr_ae (hnon.mono (fun x hx ↦ ?_))) hm
    change ‖f (x, ω)‖ₑ = ENNReal.ofReal (f (x, ω))
    rw [← ofReal_norm, Real.norm_of_nonneg hx]
  exact ⟨hi, (ofReal_integral_eq_lintegral_ofReal hi hnon).symm⟩

/-- Original independent copies on a finite positive-volume set satisfy the
source norm inequality, including extended paired norms. -/
theorem lower (f g : X × Ω → ℝ) (h : Profiles μ P D f g) (hD : MeasurableSet D)
    (q : ℝ) (hq : 1 ≤ q) (hM : MemLp (mass μ D f) (ENNReal.ofReal q) P) :
    (μ D)⁻¹ * eLpNorm (mass μ D f) (ENNReal.ofReal q) P ^ 2 ≤
      eLpNorm (fun ω ↦ ∫⁻ x in D, ENNReal.ofReal (f (x, ω) * g (x, ω)) ∂μ)
        (ENNReal.ofReal q) P := by
  have hμ₀ : ν univ ≠ 0 := by rw [Measure.restrict_apply_univ]; exact h.positive_mass.ne'
  have hμ₁ : ν univ ≠ ∞ := by rw [Measure.restrict_apply_univ]; exact h.finite_mass.ne
  have he := IndependentProfilePairNorm.lower ν P f g h.measurable_first h.measurable_second
    h.independent h.same_law q hq hμ₀ hμ₁ hM
  change (ν univ)⁻¹ * eLpNorm (mass μ D f) (ENNReal.ofReal q) P ^ 2 ≤ _ at he
  rw [Measure.restrict_apply_univ] at he
  have hEq (ω : Ω) :
      (∫⁻ x in D, ENNReal.ofReal (f (x, ω) * g (x, ω)) ∂μ) =
        ∫⁻ x in D, ENNReal.ofReal (f (x, ω)) * ENNReal.ofReal (g (x, ω)) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := μ) hD] with x hx
    exact ENNReal.ofReal_mul (h.first_nonneg (x, ω) hx)
  simpa only [hEq] using he

end BCCK.SourceIndependentPair
