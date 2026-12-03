module

public import PAM.L2FubiniSections
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.Sequences

/-! # Literal sections of the actual L² Fubini equivalence

Common subsequences of product and iterated L² approximants identify the
actual sections, without a separability assumption on the target Hilbert space.
-/

@[expose] public section
open MeasureTheory UniformSpace Set Filter
open scoped TensorProduct NNReal ENNReal Topology
noncomputable section
attribute [local instance] Classical.propDecidable
namespace PAM.L2Fubini

variable {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The literal AE-section property for the already constructed uncurry isometry. -/
def ActualSections (h : Lp (Lp E 2 μ) 2 HilbertStepEnergy.timeMeasure) : Prop :=
  ∀ᵐ t ∂HilbertStepEnergy.timeMeasure,
    (h t : Ω → E) =ᵐ[μ] fun ω ↦ uncurry HilbertStepEnergy.timeMeasure μ h (t, ω)

/-- The actual section property is closed in the original iterated L² norm. -/
theorem isClosed_actualSections : IsClosed {h | ActualSections (E := E) μ h} := by
  apply IsSeqClosed.isClosed
  intro u h hu hlim
  obtain ⟨n, hn, htime⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hp := (uncurry (E := E) HilbertStepEnergy.timeMeasure μ).continuous.tendsto h |>.comp hlim
  obtain ⟨m, hm, hprod⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hp.comp hn.tendsto_atTop)).exists_seq_tendsto_ae
  have hprod' := Measure.ae_ae_of_ae_prod hprod
  have hsections := ae_all_iff.mpr (fun k : ℕ ↦ hu (n (m k)))
  filter_upwards [htime, hprod', hsections] with t ht hp hs
  have htt := ht.comp hm.tendsto_atTop
  obtain ⟨l, hl, hsample⟩ := (tendstoInMeasure_of_tendsto_Lp htt).exists_seq_tendsto_ae
  have hseq := ae_all_iff.mpr (fun k : ℕ ↦ hs k)
  filter_upwards [hsample, hp, hseq] with ω hω hpω hsω
  have hother := hpω.comp hl.tendsto_atTop
  have he : (fun k ↦ u (n (m (l k))) t ω) =
      fun k ↦ uncurry HilbertStepEnergy.timeMeasure μ (u (n (m (l k)))) (t, ω) := by
    funext k
    exact hsω (l k)
  change Tendsto (fun k ↦ uncurry HilbertStepEnergy.timeMeasure μ (u (n (m (l k)))) (t, ω))
    atTop (𝓝 (uncurry HilbertStepEnergy.timeMeasure μ h (t, ω))) at hother
  change Tendsto (fun k ↦ u (n (m (l k))) t ω) atTop (𝓝 (h t ω)) at hω
  rw [← he] at hother
  exact tendsto_nhds_unique hω hother

/-- Literal scalar/sample tensor rows have the correct actual sections. -/
theorem actualSections_row (r : Lp E 2 μ) (k : Lp ℝ 2 HilbertStepEnergy.timeMeasure) :
    ActualSections μ (ScalarTensorLp.row HilbertStepEnergy.timeMeasure r k) := by
  have hp := Measure.ae_ae_of_ae_prod (row_ae_eq HilbertStepEnergy.timeMeasure μ r k)
  filter_upwards [ScalarTensorLp.row_ae_eq HilbertStepEnergy.timeMeasure r k, hp] with t ht hp
  rw [uncurry_row]
  rw [ht]
  filter_upwards [Lp.coeFn_smul (k t) r, hp] with ω hω hpω
  exact hω.trans hpω.symm

/-- Actual sections are preserved by the original quotient-space addition. -/
theorem ActualSections.add {h k : Lp (Lp E 2 μ) 2 HilbertStepEnergy.timeMeasure}
    (hh : ActualSections μ h) (hk : ActualSections μ k) : ActualSections μ (h + k) := by
  have hp := Measure.ae_ae_of_ae_prod (Lp.coeFn_add
    (uncurry HilbertStepEnergy.timeMeasure μ h) (uncurry HilbertStepEnergy.timeMeasure μ k))
  filter_upwards [hh, hk, Lp.coeFn_add h k, hp] with t hh hk ht hp
  rw [map_add]
  change (h + k) t =ᵐ[μ] fun ω ↦ (uncurry HilbertStepEnergy.timeMeasure μ h +
    uncurry HilbertStepEnergy.timeMeasure μ k) (t, ω)
  rw [ht]
  filter_upwards [Lp.coeFn_add (h t) (k t), hh, hk, hp] with ω hω hhω hkω hpω
  simp only [Pi.add_apply] at hω hpω
  rw [hhω, hkω] at hω
  exact hω.trans hpω.symm

/-- The actual uncurry map has literal almost-everywhere sections, with no separability premise. -/
theorem uncurry_ae_sections (h : Lp (Lp E 2 μ) 2 HilbertStepEnergy.timeMeasure) :
    ∀ᵐ t ∂HilbertStepEnergy.timeMeasure,
      (h t : Ω → E) =ᵐ[μ] fun ω ↦ uncurry HilbertStepEnergy.timeMeasure μ h (t, ω) := by
  obtain ⟨z, rfl⟩ := ScalarTensorLp.surjective_realize (S := Lp E 2 μ) HilbertStepEnergy.timeMeasure h
  change ActualSections μ (ScalarTensorLp.realize HilbertStepEnergy.timeMeasure z)
  refine Completion.induction_on z
    ((isClosed_actualSections μ).preimage (ScalarTensorLp.realize HilbertStepEnergy.timeMeasure).continuous) ?_
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul r k =>
    rw [ScalarTensorLp.realize_tmul]
    exact actualSections_row μ r k
  | add z w hz hw =>
    simp only [Completion.coe_add, map_add]
    exact hz.add μ hw

/-- The inverse sigma-finite equivalence returns the actual sections of every product L² class. -/
theorem equivalenceSigmaFinite_ae_sections
    (f : Lp E 2 (HilbertStepEnergy.timeMeasure.prod μ)) :
    ∀ᵐ t ∂HilbertStepEnergy.timeMeasure,
      ((equivalenceSigmaFinite μ f) t : Ω → E) =ᵐ[μ] fun ω ↦ f (t, ω) := by
  have h := uncurry_ae_sections μ (equivalenceSigmaFinite μ f)
  have he := (equivalenceSigmaFinite (E := E) μ).symm_apply_apply f
  change uncurry HilbertStepEnergy.timeMeasure μ (equivalenceSigmaFinite μ f) = f at he
  rwa [he] at h

/-- Any supplied actual section curve is genuinely AE strongly measurable in L². -/
theorem aestronglyMeasurable_of_sections
    (f : Lp E 2 (HilbertStepEnergy.timeMeasure.prod μ)) (h : ℝ≥0 → Lp E 2 μ)
    (hs : ∀ᵐ t ∂HilbertStepEnergy.timeMeasure, (h t : Ω → E) =ᵐ[μ] fun ω ↦ f (t, ω)) :
    AEStronglyMeasurable h HilbertStepEnergy.timeMeasure := by
  have he : h =ᵐ[HilbertStepEnergy.timeMeasure] equivalenceSigmaFinite μ f := by
    filter_upwards [hs, equivalenceSigmaFinite_ae_sections μ f] with t ht hf
    exact Lp.ext (ht.trans hf.symm)
  exact (Lp.aestronglyMeasurable (equivalenceSigmaFinite μ f)).congr he.symm

/-- Joint product L² membership implies AE time measurability of the literal section classes. -/
theorem aestronglyMeasurable_of_memLp_sections
    {f : ℝ≥0 × Ω → E} (hf : MemLp f 2 (HilbertStepEnergy.timeMeasure.prod μ))
    (h : ℝ≥0 → Lp E 2 μ)
    (hs : ∀ᵐ t ∂HilbertStepEnergy.timeMeasure, (h t : Ω → E) =ᵐ[μ] fun ω ↦ f (t, ω)) :
    AEStronglyMeasurable h HilbertStepEnergy.timeMeasure := by
  apply aestronglyMeasurable_of_sections μ (hf.toLp f) h
  filter_upwards [hs, Measure.ae_ae_of_ae_prod hf.coeFn_toLp] with t ht hf
  exact ht.trans (Filter.EventuallyEq.symm hf)

/-- Almost every literal section of a genuine product L² function is in the original L² space. -/
theorem memLp_sections_ae {f : ℝ≥0 × Ω → E}
    (hf : MemLp f 2 (HilbertStepEnergy.timeMeasure.prod μ)) :
    ∀ᵐ t ∂HilbertStepEnergy.timeMeasure, MemLp (fun ω ↦ f (t, ω)) 2 μ := by
  filter_upwards [equivalenceSigmaFinite_ae_sections μ (hf.toLp f),
    Measure.ae_ae_of_ae_prod hf.coeFn_toLp] with t ht hf'
  exact (memLp_congr_ae (ht.trans hf')).mp
    (Lp.memLp (equivalenceSigmaFinite μ (hf.toLp f) t))

/-- Canonical literal section class, with zero only on the exceptional non-L² sections. -/
def actualSection (f : ℝ≥0 × Ω → E) (t : ℝ≥0) : Lp E 2 μ :=
  if ht : MemLp (fun ω ↦ f (t, ω)) 2 μ then ht.toLp (fun ω ↦ f (t, ω)) else 0

omit [SigmaFinite μ] [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem actualSection_ae_eq (f : ℝ≥0 × Ω → E) (t : ℝ≥0)
    (ht : MemLp (fun ω ↦ f (t, ω)) 2 μ) :
    (actualSection μ f t : Ω → E) =ᵐ[μ] fun ω ↦ f (t, ω) := by
  rw [actualSection, dite_eq_left ht]
  exact ht.coeFn_toLp

/-- The actual, canonically encoded L² sections are AE strongly measurable, without separability. -/
theorem aestronglyMeasurable_actualSection {f : ℝ≥0 × Ω → E}
    (hf : MemLp f 2 (HilbertStepEnergy.timeMeasure.prod μ)) :
    AEStronglyMeasurable (actualSection μ f) HilbertStepEnergy.timeMeasure := by
  apply aestronglyMeasurable_of_memLp_sections μ hf (actualSection μ f)
  filter_upwards [memLp_sections_ae μ hf] with t ht
  exact actualSection_ae_eq μ f t ht

/-- Local product L² membership gives the actual L²-valued section curve on its horizon. -/
theorem aestronglyMeasurable_on_horizon {f : ℝ≥0 × Ω → E} (T : ℝ≥0)
    (hf : MemLp ((Ioc 0 T ×ˢ (univ : Set Ω)).indicator f) 2 (HilbertStepEnergy.timeMeasure.prod μ))
    (h : ℝ≥0 → Lp E 2 μ)
    (hs : ∀ᵐ t ∂HilbertStepEnergy.timeMeasure, (h t : Ω → E) =ᵐ[μ] fun ω ↦ f (t, ω)) :
    AEStronglyMeasurable h (HilbertStepEnergy.timeMeasure.restrict (Ioc 0 T)) := by
  have hi : AEStronglyMeasurable ((Ioc 0 T).indicator h) HilbertStepEnergy.timeMeasure := by
    apply aestronglyMeasurable_of_memLp_sections μ hf ((Ioc 0 T).indicator h)
    filter_upwards [hs] with t ht
    by_cases hm : t ∈ Ioc 0 T
    · filter_upwards [ht] with ω hω
      simpa only [indicator_of_mem hm, indicator_of_mem (show (t, ω) ∈ Ioc 0 T ×ˢ univ from ⟨hm, mem_univ _⟩)] using hω
    · filter_upwards [Lp.coeFn_zero E 2 μ] with ω hω
      simpa only [indicator_of_notMem hm,
        indicator_of_notMem (show (t, ω) ∉ Ioc 0 T ×ˢ univ from fun h ↦ hm h.1), Pi.zero_apply] using hω
  apply hi.restrict.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact indicator_of_mem ht h

end PAM.L2Fubini
