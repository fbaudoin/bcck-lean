module
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
/-! # Countably many spatial tests determine random-density nonnegativity

An actual integrable real density defines a finite variation measure. Approximation
by a generating algebra for that measure extends the tested positivity to all
measurable sets. A countable generating algebra then permits one full event for
random rows, without requiring the underlying spatial measure to be finite.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal symmDiff
noncomputable section
namespace BCCK.CountableIntegralNonneg
variable {X : Type*} [mX : MeasurableSpace X] (μ : Measure X)

theorem abs_setIntegral_sub_le (g : X → ℝ) (hg : Integrable g μ)
    (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    |(∫ x in A, g x ∂μ) - (∫ x in B, g x ∂μ)| ≤ ∫ x in A ∆ B, |g x| ∂μ := by
  have he : (∫ x in A, g x ∂μ) - (∫ x in B, g x ∂μ) =
      ∫ x, A.indicator g x - B.indicator g x ∂μ := by
    rw [integral_sub (hg.indicator hA) (hg.indicator hB),
      integral_indicator hA, integral_indicator hB]
  rw [he, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  rw [← integral_indicator (hA.symmDiff hB)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
    simp [ha, hb, Real.norm_eq_abs,Set.mem_symmDiff]

def variation (g : X → ℝ) : Measure X := μ.withDensity (fun x ↦ ENNReal.ofReal |g x|)

theorem finite_variation (g : X → ℝ) (hg : Integrable g μ) : IsFiniteMeasure (variation μ g) := by
  apply isFiniteMeasure_withDensity
  simpa only [← Real.enorm_eq_ofReal_abs] using hg.2.ne

theorem variation_real (g : X → ℝ) (hg : Integrable g μ) (A : Set X)
    (hA : MeasurableSet A) : (variation μ g).real A = ∫ x in A, |g x| ∂μ := by
  rw [Measure.real, variation, withDensity_apply _ hA]
  have hi : Integrable (fun x ↦ |g x|) (μ.restrict A) := by
    simpa only [Real.norm_eq_abs] using hg.norm.restrict
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun _ ↦ abs_nonneg _))]
  exact ENNReal.toReal_ofReal (integral_nonneg (fun _ ↦ abs_nonneg _))

/-- A generating algebra determines nonnegativity of an actual integrable density. -/
theorem ae_nonneg_of_algebra (C : Set (Set X)) (hC : IsSetAlgebra C)
    (hgen : mX = MeasurableSpace.generateFrom C) (g : X → ℝ) (hg : Integrable g μ)
    (hpos : ∀ A ∈ C, 0 ≤ ∫ x in A, g x ∂μ) : 0 ≤ᵐ[μ] g := by
  let ρ := variation μ g
  let : IsFiniteMeasure ρ := finite_variation μ g hg
  have hDense := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite ρ hC hgen
  apply ae_nonneg_of_forall_setIntegral_nonneg hg
  intro B hB _
  by_contra hn
  have hb : (∫ x in B, g x ∂μ) < 0 := lt_of_not_ge hn
  let ε := -(∫ x in B, g x ∂μ)
  have hε : 0 < ε := neg_pos.mpr hb
  obtain ⟨A, hAC, hsmall⟩ := hDense.approx B hB (measure_ne_top ρ B) ε hε
  have hAm := hDense.measurable A hAC
  have hSmall : ρ.real (B ∆ A) < ε := by
    have hh := (ENNReal.toReal_lt_toReal (measure_ne_top ρ _)
      ENNReal.ofReal_ne_top).mpr hsmall
    simpa only [Measure.real, ENNReal.toReal_ofReal hε.le] using hh
  have hDiff := abs_setIntegral_sub_le μ g hg B A hB hAm
  rw [← variation_real μ g hg (B ∆ A) (hB.symmDiff hAm)] at hDiff
  have hlt := hDiff.trans_lt hSmall
  have hp := hpos A hAC
  have ha := neg_le_abs ((∫ x in B, g x ∂μ) - (∫ x in A, g x ∂μ))
  dsimp only [ε] at hlt
  linarith

/-- Countably many tests can be imposed on one probability-full event. -/
theorem ae_ae_nonneg_of_algebra {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : Set (Set X)) (hCount : C.Countable) (hC : IsSetAlgebra C)
    (hgen : mX = MeasurableSpace.generateFrom C) (g : Ω → X → ℝ)
    (hg : ∀ᵐ ω ∂P, Integrable (g ω) μ)
    (hpos : ∀ A ∈ C, ∀ᵐ ω ∂P, 0 ≤ ∫ x in A, g ω x ∂μ) :
    ∀ᵐ ω ∂P, 0 ≤ᵐ[μ] g ω := by
  let : Countable C := hCount.to_subtype
  have hAll : ∀ᵐ ω ∂P, ∀ A : C, 0 ≤ ∫ x in (A : Set X), g ω x ∂μ :=
    ae_all_iff.mpr (fun A ↦ hpos A A.property)
  filter_upwards [hg, hAll] with ω hi hp
  exact ae_nonneg_of_algebra μ C hC hgen (g ω) hi (fun A hA ↦ hp ⟨A, hA⟩)

/-- A fixed countable determining algebra, independent of the random density. -/
theorem exists_countable_generating_algebra [MeasurableSpace.CountablyGenerated X] :
    ∃ C : Set (Set X), C.Countable ∧ IsSetAlgebra C ∧
      mX = MeasurableSpace.generateFrom C := by
  refine ⟨generateSetAlgebra (MeasurableSpace.countableGeneratingSet X),
    countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet,
    isSetAlgebra_generateSetAlgebra, ?_⟩
  rw [generateFrom_generateSetAlgebra_eq, MeasurableSpace.generateFrom_countableGeneratingSet]

/-- Testing every measurable indicator implies rowwise nonnegativity without a
simultaneous null set for an uncountable family of tests. -/
theorem ae_ae_nonneg [MeasurableSpace.CountablyGenerated X]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (g : Ω → X → ℝ)
    (hg : ∀ᵐ ω ∂P, Integrable (g ω) μ)
    (hpos : ∀ A, MeasurableSet A → ∀ᵐ ω ∂P, 0 ≤ ∫ x in A, g ω x ∂μ) :
    ∀ᵐ ω ∂P, 0 ≤ᵐ[μ] g ω := by
  obtain ⟨C, hCount, hC, hgen⟩ := exists_countable_generating_algebra (X := X)
  apply ae_ae_nonneg_of_algebra μ P C hCount hC hgen g hg
  intro A hA
  apply hpos A
  rw [hgen]
  exact MeasurableSpace.measurableSet_generateFrom hA
end BCCK.CountableIntegralNonneg
