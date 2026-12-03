module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Passage to a limit of actual terminal moments by Fatou's lemma -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace BCCK.MomentFatou
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- An original almost-sure limit has a true finite moment under a converging real upper bound. -/
theorem abs_rpow_integrable_le (p : ℝ) (hp : 0 ≤ p) (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (hY : AEMeasurable Y P) (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω)))
    (hX : ∀ n, Integrable (fun ω ↦ |X n ω|^p) P)
    (a : ℕ → ℝ) (b : ℝ) (hb : 0 ≤ b) (ha : Tendsto a atTop (𝓝 b))
    (hbound : ∀ n, (∫ ω, |X n ω|^p ∂P) ≤ a n) :
    Integrable (fun ω ↦ |Y ω|^p) P ∧ (∫ ω, |Y ω|^p ∂P) ≤ b := by
  let F (n : ℕ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (|X n ω|^p)
  let G (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (|Y ω|^p)
  have hm (n : ℕ) : AEMeasurable (F n) P := (hX n).aemeasurable.ennreal_ofReal
  have hc : Continuous (fun z : ℝ ↦ ENNReal.ofReal (|z|^p)) :=
    ENNReal.continuous_ofReal.comp (continuous_abs.rpow_const (fun _ ↦ Or.inr hp))
  have hlim' : (fun ω ↦ liminf (fun n ↦ F n ω) atTop) =ᵐ[P] G := by
    filter_upwards [hlim] with ω hω
    exact (hc.continuousAt.tendsto.comp hω).liminf_eq
  have hXn (n : ℕ) : 0 ≤ᵐ[P] (fun ω ↦ |X n ω|^p) :=
    Eventually.of_forall (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hb' : (∫⁻ ω, G ω ∂P) ≤ ENNReal.ofReal b := by
    rw [lintegral_congr_ae hlim'.symm]
    refine (lintegral_liminf_le' hm).trans ?_
    rw [← (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ha).liminf_eq]
    simp only [Filter.liminf_eq_iSup_iInf_of_nat]
    refine iSup_mono (fun k ↦ iInf_mono (fun n ↦ iInf_mono (fun _ ↦ ?_)))
    change (∫⁻ ω, ENNReal.ofReal (|X n ω|^p) ∂P) ≤ ENNReal.ofReal (a n)
    rw [← ofReal_integral_eq_lintegral_ofReal (hX n) (hXn n)]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have hYn : 0 ≤ᵐ[P] (fun ω ↦ |Y ω|^p) :=
    Eventually.of_forall (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hYG : Integrable (fun ω ↦ |Y ω|^p) P := by
    refine ⟨((continuous_abs.measurable.comp_aemeasurable hY).pow_const _).aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal hYn).mpr
    exact lt_of_le_of_lt hb' ENNReal.ofReal_lt_top
  refine ⟨hYG,(ENNReal.ofReal_le_ofReal_iff hb).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hYG hYn]
  exact hb'

end BCCK.MomentFatou
