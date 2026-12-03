module

public import BCCK.AdmissiblePastMeasurability

/-! # Original scalar adaptation gives a.e. temporal Hilbert adaptation

Sample L² membership is derived for almost every original time, not assumed
at every time. Actual covariance classes and their chosen section L² classes
are reconciled before applying the spatial coarser-measurability theorem.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

namespace BCCK.AdmissibleTemporalAdaptation

variable {T Ω X : Type*} [MeasurableSpace T] [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  (ν : Measure T) [SigmaFinite ν] (P : Measure Ω) [IsFiniteMeasure P]
  (μ : Measure X) [SigmaFinite μ] {K : X → X → ℝ≥0∞}
  (hK : Measurable (Function.uncurry K))

/-- Original product L² and scalar adapted sections yield coarser Hilbert measurability
for a.e. time, including the actual original full-test covariance interpretation. -/
theorem aestronglyMeasurable_sections
    (Φ : (T × Ω) × X → ℝ) (hΦ : Measurable Φ)
    (g : Lp (AdmissibleJointFields.Hilbert μ hK) 2 (ν.prod P))
    (hg : AdmissibleJointCorrespondence.Realizes (ν.prod P) μ hK Φ g)
    (σ : T → MeasurableSpace Ω) (hσ : ∀ t, σ t ≤ mΩ)
    (ha : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      AEStronglyMeasurable[σ t] (fun ω ↦ Φ ((t, ω), x)) P) :
    ∀ᵐ t ∂ν, AEStronglyMeasurable[σ t]
      (fun ω ↦ g (t, ω)) P := by
  have hi : Integrable (fun q : T × Ω ↦ ‖g q‖ ^ 2) (ν.prod P) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have hclasses := Measure.ae_ae_of_ae_prod hg
  filter_upwards [hi.prod_right_ae, hclasses, ha] with t ht hclass htadapt
  have hMem : MemLp (fun ω ↦ g (t, ω)) 2 P :=
    (memLp_two_iff_integrable_sq_norm
      ((Lp.stronglyMeasurable g).comp_measurable measurable_prodMk_left).aestronglyMeasurable).mpr ht
  let G : Lp (AdmissibleJointFields.Hilbert μ hK) 2 P := hMem.toLp (fun ω ↦ g (t, ω))
  have hrep : AdmissibleJointCorrespondence.Realizes P μ hK
      (fun q : Ω × X ↦ Φ ((t, q.1), q.2)) G := by
    filter_upwards [hclass, hMem.coeFn_toLp] with ω hω hGω
    obtain ⟨hadm, he⟩ := hω
    exact ⟨hadm, hGω.trans he⟩
  have hmeas : Measurable (fun q : Ω × X ↦ Φ ((t, q.1), q.2)) :=
    hΦ.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hm := AdmissiblePastMeasurability.field μ P hK _ hmeas G hrep
    (σ t) (hσ t) htadapt
  exact hm.congr hMem.coeFn_toLp

end BCCK.AdmissibleTemporalAdaptation
