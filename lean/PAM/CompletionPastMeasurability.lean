module

public import PAM.IndependenceCompletion
public import PAM.NoiseCompletion
public import PAM.SpatialNoiseFiltration
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-!
# Scalar representatives before null-set augmentation

Completing a past sigma algebra by ambient null sets changes no scalar random
variable modulo ambient almost-everywhere equality. The ambient probability
space need not be complete. In particular this is not a claim that the
augmented past is contained in the original ambient sigma algebra.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal Topology BigOperators Classical

noncomputable section

namespace PAM.CompletionPastMeasurability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- A simple augmented-past observable has a genuinely raw-past measurable
representative. Only finitely many event replacements are needed. -/
theorem simpleFunc_exists_raw (m : MeasurableSpace Ω)
    (f : @SimpleFunc Ω (IndependenceCompletion.augment m μ) ℝ) :
    ∃ g : Ω → ℝ, StronglyMeasurable[m] g ∧ g =ᵐ[μ] f := by
  let : MeasurableSpace Ω := IndependenceCompletion.augment m μ
  let r : Finset ℝ := f.finite_range'.toFinset
  have hr (ω : Ω) : f ω ∈ r := f.finite_range'.mem_toFinset.mpr ⟨ω, rfl⟩
  have hset (v : ℝ) : ∃ s : Set Ω, MeasurableSet[m] s ∧
      (f ⁻¹' {v} : Set Ω) =ᵐ[μ] s :=
    (IndependenceCompletion.measurableSet_augment_iff m _).mp
      (f.measurableSet_fiber' v)
  choose s hs he using hset
  let g : Ω → ℝ := fun ω ↦ ∑ v ∈ r, (s v).indicator (fun _ ↦ v) ω
  have hg : StronglyMeasurable[m] g := by
    apply Finset.stronglyMeasurable_fun_sum
    intro v _
    exact stronglyMeasurable_const.indicator (hs v)
  refine ⟨g, hg, ?_⟩
  have hall : ∀ᵐ ω ∂μ, ∀ v : r,
      ω ∈ (f ⁻¹' {(v : ℝ)} : Set Ω) ↔ ω ∈ s v :=
    ae_all_iff.mpr (fun v ↦ (he v).mono (fun _ h ↦ h.to_iff))
  filter_upwards [hall] with ω hω
  dsimp only [g]
  rw [Finset.sum_eq_single (f ω)]
  · rw [Set.indicator_of_mem ((hω ⟨f ω, hr ω⟩).mp rfl)]
  · intro v hv hne
    apply Set.indicator_of_notMem
    intro hvs
    exact hne ((hω ⟨v, hv⟩).mpr hvs).symm
  · intro hf
    exact (hf (hr ω)).elim

/-- Every strongly measurable scalar observable for the augmented past has a
raw-past strongly measurable representative for the original ambient measure.
No completeness, filtration containment or covariance bound is assumed. -/
theorem stronglyMeasurable_augment_aestronglyMeasurable (m : MeasurableSpace Ω)
    {f : Ω → ℝ} (hf : StronglyMeasurable[IndependenceCompletion.augment m μ] f) :
    AEStronglyMeasurable[m] f μ := by
  choose g hg he using fun n ↦ simpleFunc_exists_raw m (hf.approx n)
  let h : Ω → ℝ := fun ω ↦ limUnder atTop (fun n ↦ g n ω)
  have hh : StronglyMeasurable[m] h := StronglyMeasurable.limUnder hg
  refine ⟨h, hh, ?_⟩
  have hall : ∀ᵐ ω ∂μ, ∀ n : ℕ, g n ω = hf.approx n ω :=
    ae_all_iff.mpr he
  filter_upwards [hall] with ω hω
  have ht : Tendsto (fun n ↦ g n ω) atTop (𝓝 (f ω)) := by
    simpa only [hω] using hf.tendsto_approx ω
  exact ht.limUnder_eq.symm

/-- Borel-measurable real observables of the augmented past descend to raw-past
almost-everywhere strongly measurable observables. -/
theorem measurable_augment_aestronglyMeasurable (m : MeasurableSpace Ω)
    {f : Ω → ℝ} (hf : Measurable[IndependenceCompletion.augment m μ] f) :
    AEStronglyMeasurable[m] f μ :=
  stronglyMeasurable_augment_aestronglyMeasurable m hf.stronglyMeasurable

/-- Adding ambient null sets does not enlarge the scalar a.e. strongly
measurable classes, even on a noncomplete ambient space. -/
theorem aestronglyMeasurable_augment_iff (m : MeasurableSpace Ω) (f : Ω → ℝ) :
    AEStronglyMeasurable[IndependenceCompletion.augment m μ] f μ ↔
      AEStronglyMeasurable[m] f μ := by
  constructor
  · rintro ⟨g, hg, hfg⟩
    exact (stronglyMeasurable_augment_aestronglyMeasurable m hg).congr hfg.symm
  · rintro ⟨g, hg, hfg⟩
    exact ⟨g, hg.mono (IndependenceCompletion.le_augment m), hfg⟩

/-- The same descent applies to any intermediate past lying below the ambient
null-set augmentation. This upper inclusion need not imply ambient completeness. -/
theorem measurable_of_le_augment_aestronglyMeasurable (m n : MeasurableSpace Ω)
    (hn : n ≤ IndependenceCompletion.augment m μ) {f : Ω → ℝ}
    (hf : Measurable[n] f) : AEStronglyMeasurable[m] f μ :=
  measurable_augment_aestronglyMeasurable m (hf.mono hn le_rfl)

/-- Intrinsic completion using null sets for the trimmed past measure lies
below augmentation by ambient null sets. Hence the source's intrinsic
completion is included in the generic intermediate-filtration interface. -/
theorem intrinsicCompletion_le_augment (m : MeasurableSpace Ω) (hm : m ≤ mΩ) :
    @eventuallyMeasurableSpace Ω m (ae (μ.trim hm)) inferInstance ≤
      IndependenceCompletion.augment m μ := by
  rintro s ⟨t, ht, hst⟩
  exact ⟨t, ht, ae_eq_of_ae_eq_trim hst⟩

/-- An actual scalar observable measurable in the completed noise's terminal
past has a representative measurable in the original noise's raw terminal past.
The noise coordinates and underlying samples are preserved exactly. -/
theorem completedNatural_measurable_raw {V : Type*}
    (N : IntrinsicSimpleIntegral.Noise Ω V μ) (t : ℝ≥0)
    (f : NullMeasurableSpace Ω μ → ℝ)
    (hf : Measurable[SpatialNoiseFiltration.completedNatural
      (NoiseCompletion.noise N).W (NoiseCompletion.noise N).measurable μ.completion t] f) :
    AEStronglyMeasurable[SpatialNoiseFiltration.natural N.W N.measurable t]
      (fun ω : Ω ↦ f ω) μ := by
  apply measurable_augment_aestronglyMeasurable
  change Measurable[IndependenceCompletion.augment
    (SpatialNoiseFiltration.natural N.W N.measurable t) μ] (fun ω : Ω ↦ f ω) at hf
  exact hf

/-- Completed-past a.e. strong measurability, as supplied by an actual completed
solution's L² sections, descends to the original raw past and original measure. -/
theorem completedNatural_aestronglyMeasurable_raw {V : Type*}
    (N : IntrinsicSimpleIntegral.Noise Ω V μ) (t : ℝ≥0)
    (f : NullMeasurableSpace Ω μ → ℝ)
    (hf : AEStronglyMeasurable[SpatialNoiseFiltration.completedNatural
      (NoiseCompletion.noise N).W (NoiseCompletion.noise N).measurable μ.completion t]
        f μ.completion) :
    AEStronglyMeasurable[SpatialNoiseFiltration.natural N.W N.measurable t]
      (fun ω : Ω ↦ f ω) μ := by
  apply (aestronglyMeasurable_augment_iff _ _).mp
  change AEStronglyMeasurable[IndependenceCompletion.augment
    (SpatialNoiseFiltration.natural N.W N.measurable t) μ] (fun ω : Ω ↦ f ω) μ at hf
  exact hf

end PAM.CompletionPastMeasurability
