module

public import BCCK.IsonormalConstruction
public import PAM.IndependenceCompletion
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-! # The actual positive-time Hilbert space and its white-in-time Gaussian noise

The source `def:H-alpha` is `L²((0,∞);H)` for its spatial Hilbert space H.
Temporal support is defined through actual continuous restriction maps, and
orthogonality of disjoint supports is proved from the integral inner product.
The noise is the constructed complete-product realization, not a supplied law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped Topology ENNReal

noncomputable section
namespace BCCK.TemporalNoise

/-- Original Lebesgue time measure restricted to the source positive time domain. -/
def timeMeasure : Measure ℝ := volume.restrict (Ioi (0 : ℝ))

/-- Actual positive-time Bochner L² Hilbert space. -/
abbrev Space (H : Type*) [NormedAddCommGroup H] := Lp H 2 timeMeasure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
/-- Completeness of the original temporal L² space. -/
theorem complete_space [CompleteSpace H] : CompleteSpace (Space H) := inferInstance

omit [InnerProductSpace ℝ H] in
/-- Spatial separability gives temporal separability on the original time measure. -/
theorem separable_space [SeparableSpace H] : SeparableSpace (Space H) := by
  have : SigmaFinite timeMeasure := inferInstanceAs (SigmaFinite (volume.restrict (Ioi (0 : ℝ))))
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  infer_instance

/-- Every separable complete spatial Hilbert space gives an actual countably indexed temporal
Gaussian realization on the complete product probability space. -/
theorem exists_countable_noise [CompleteSpace H] [SeparableSpace H] :
    ∃ (s : Set (Space H)) (_ : Countable s) (b : HilbertBasis s ℝ (Space H)),
      IsGaussianProcess (fun f : Space H ↦ (IsonormalConstruction.realization b f :
        IsonormalConstruction.Sample s → ℝ)) (IsonormalConstruction.law s) := by
  have : SeparableSpace (Space H) := separable_space (H := H)
  obtain ⟨s, hs, b, hg, _, _⟩ :=
    IsonormalConstruction.exists_countable_realization (H := Space H)
  exact ⟨s, hs, b, hg⟩

/-- The time Hilbert pairing is the actual Bochner integral in the source. -/
theorem inner_eq_timeIntegral (f g : Space H) :
    inner ℝ f g = ∫ t in Ioi (0 : ℝ), inner ℝ (f t) (g t) := by
  rw [L2.inner_def]
  rfl

/-- The temporal squared norm is the original integral of the spatial squared norm. -/
theorem norm_sq_eq_timeIntegral (f : Space H) :
    ‖f‖ ^ 2 = ∫ t in Ioi (0 : ℝ), ‖f t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_timeIntegral]
  simp only [real_inner_self_eq_norm_sq]

/-- Continuous restriction to a temporal measurable subset, with the actual restricted measure. -/
def restriction (A : Set ℝ) : Space H →L[ℝ] Lp H 2 (timeMeasure.restrict A) :=
  Lp.LpToLpOfMeasureLeSMul (by simp : (1 : ℝ≥0∞) ≠ ∞)
    (by simpa using Measure.restrict_le_self (μ := timeMeasure) (s := A))

/-- The closed subspace of temporal tests vanishing outside the indicated set. -/
def supported (A : Set ℝ) : Submodule ℝ (Space H) := (restriction (H := H) Aᶜ).ker

/-- Actual support subspaces are closed kernels of continuous restriction. -/
theorem isClosed_supported (A : Set ℝ) : IsClosed (supported (H := H) A : Set (Space H)) :=
  (restriction (H := H) Aᶜ).isClosed_ker

/--
Restriction preserves every original representative almost everywhere on the restricted measure. -/
theorem restriction_ae (A : Set ℝ) (f : Space H) :
    (restriction A f : ℝ → H) =ᵐ[timeMeasure.restrict A] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ f

/-- Membership is exactly the source a.e.-support condition. -/
theorem mem_supported_iff (A : Set ℝ) (hA : MeasurableSet A) (f : Space H) :
    f ∈ supported A ↔ ∀ᵐ r ∂timeMeasure, r ∉ A → f r = 0 := by
  change restriction Aᶜ f = 0 ↔ _
  rw [Lp.eq_zero_iff_ae_eq_zero]
  constructor
  · intro hf
    exact (ae_restrict_iff' hA.compl).mp ((restriction_ae Aᶜ f).symm.trans hf)
  · intro hf
    exact (restriction_ae Aᶜ f).trans ((ae_restrict_iff' hA.compl).mpr hf)

/-- Enlarging temporal support enlarges the corresponding actual subspace. -/
theorem supported_mono {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : A ⊆ B) : supported (H := H) A ≤ supported B := by
  intro f hf
  apply (mem_supported_iff B hB f).mpr
  filter_upwards [(mem_supported_iff A hA f).mp hf] with r hr hnot
  exact hr (fun h ↦ hnot (hAB h))

/-- Disjoint time supports have zero actual temporal Hilbert pairing. -/
theorem inner_eq_zero_of_disjoint {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) (f g : Space H) (hf : f ∈ supported A) (hg : g ∈ supported B) :
    inner ℝ f g = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [(mem_supported_iff A hA f).mp hf,
    (mem_supported_iff B hB g).mp hg] with r hr hs
  change inner ℝ (f r) (g r) = 0
  by_cases h : r ∈ A
  · have hn : r ∉ B := fun hb ↦ Set.disjoint_left.mp hAB h hb
    rw [hs hn, inner_zero_right]
  · rw [hr h, inner_zero_left]

variable {ι : Type*} (b : HilbertBasis ι ℝ (Space H))

/-- Actual Gaussian noise on the positive-time Hilbert space. -/
def noise (f : Space H) : Lp ℝ 2 (IsonormalConstruction.law ι) :=
  IsonormalConstruction.realization b f

/-- The actual covariance is the original time-integrated Hilbert inner product. -/
theorem noise_covariance (f g : Space H) :
    covariance (noise b f : IsonormalConstruction.Sample ι → ℝ)
      (noise b g : IsonormalConstruction.Sample ι → ℝ) (IsonormalConstruction.law ι) =
        inner ℝ f g := by
  rw [covariance_eq_sub (Lp.memLp (noise b f)) (Lp.memLp (noise b g))]
  change (∫ ω, noise b f ω * noise b g ω ∂IsonormalConstruction.law ι) -
    (∫ ω, noise b f ω ∂IsonormalConstruction.law ι) *
    (∫ ω, noise b g ω ∂IsonormalConstruction.law ι) = _
  rw [show (∫ ω, noise b f ω ∂IsonormalConstruction.law ι) = 0 from
      IsonormalConstruction.mean_realization b f,
    zero_mul, sub_zero]
  exact IsonormalConstruction.covariance_realization b f g

/-- Literal source covariance formula: expectation equals the integrated spatial Hilbert pairing. -/
theorem noise_pairing (f g : Space H) :
    (∫ ω, noise b f ω * noise b g ω ∂IsonormalConstruction.law ι) =
      ∫ t in Ioi (0 : ℝ), inner ℝ (f t) (g t) := by
  rw [show (∫ ω, noise b f ω * noise b g ω ∂IsonormalConstruction.law ι) = inner ℝ f g from
    IsonormalConstruction.covariance_realization b f g, inner_eq_timeIntegral]

/-- The entire actual fields of noise on disjoint temporal supports are independent. -/
theorem independent_supported {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) :
    IndepFun (fun ω (f : supported (H := H) A) ↦ noise b f ω)
      (fun ω (g : supported (H := H) B) ↦ noise b g ω) (IsonormalConstruction.law ι) := by
  have hG := (IsonormalConstruction.jointly_gaussian_realization b).comp_right
    (Sum.elim (fun f : supported (H := H) A ↦ (f : Space H))
      (fun g : supported (H := H) B ↦ (g : Space H)))
  have hG' : IsGaussianProcess
      (Sum.elim (fun f : supported (H := H) A ↦ (noise b f : IsonormalConstruction.Sample ι → ℝ))
        (fun g : supported (H := H) B ↦ (noise b g : IsonormalConstruction.Sample ι → ℝ)))
      (IsonormalConstruction.law ι) :=
    hG.congr (fun u ↦ by cases u <;> exact EventuallyEq.rfl)
  apply hG'.indepFun_of_covariance_eq_zero
    (fun f : supported (H := H) A ↦ (Lp.aestronglyMeasurable (noise b f)).aemeasurable)
    (fun g : supported (H := H) B ↦ (Lp.aestronglyMeasurable (noise b g)).aemeasurable)
  intro f g
  rw [noise_covariance]
  exact inner_eq_zero_of_disjoint (H := H) hA hB hAB
    (f : Space H) (g : Space H) f.property g.property

/-- Arbitrary families of pairwise disjoint measurable temporal supports give independent actual
noise fields, including every finite family of deterministic disjoint intervals. -/
theorem independent_family {J : Type*} (A : J → Set ℝ)
    (hA : ∀ j, MeasurableSet (A j)) (hdis : Pairwise (fun j k ↦ Disjoint (A j) (A k))) :
    iIndepFun (fun j ω (f : supported (H := H) (A j)) ↦ noise b f ω)
      (IsonormalConstruction.law ι) := by
  have hG := (IsonormalConstruction.jointly_gaussian_realization b).comp_right
    (fun p : (j : J) × supported (H := H) (A j) ↦ (p.2 : Space H))
  apply hG.iIndepFun_of_covariance_eq_zero
    (fun j (f : supported (H := H) (A j)) ↦
      (Lp.aestronglyMeasurable (noise b f)).aemeasurable)
  intro j k hjk f g
  rw [noise_covariance]
  exact inner_eq_zero_of_disjoint (H := H) (hA j) (hA k) (hdis hjk)
    (f : Space H) (g : Space H) f.property g.property

/-- The sigma algebra generated by every noise test supported in a specified time set. -/
@[instance_reducible]
def supportedSigma (A : Set ℝ) : MeasurableSpace (IsonormalConstruction.Sample ι) :=
  ⨆ f : supported (H := H) A, (inferInstance : MeasurableSpace ℝ).comap (noise b f)

/-- The generated temporal noise sigma algebra is contained in the actual complete ambient one. -/
theorem supportedSigma_le (A : Set ℝ) :
    supportedSigma b A ≤ (inferInstance : MeasurableSpace (IsonormalConstruction.Sample ι)) := by
  apply iSup_le
  intro f
  exact (Lp.stronglyMeasurable (noise b f)).measurable.comap_le

/-- The field-valued comap and the coordinate-generated sigma algebra agree exactly. -/
theorem supportedSigma_eq_comap (A : Set ℝ) :
    supportedSigma b A = MeasurableSpace.comap
      (fun ω (f : supported (H := H) A) ↦ noise b f ω) inferInstance := by
  simp only [supportedSigma, MeasurableSpace.pi, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp, Function.comp_def]

/-- Disjoint temporal support sigma algebras are independent. -/
theorem independent_supportedSigma {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : Disjoint A B) :
    Indep (supportedSigma b A) (supportedSigma b B) (IsonormalConstruction.law ι) := by
  rw [supportedSigma_eq_comap, supportedSigma_eq_comap]
  exact (independent_supported b hA hB hAB)

/-- Raw temporal support sigma algebras are monotone for measurable nested time sets. -/
theorem supportedSigma_mono {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : A ⊆ B) : supportedSigma b A ≤ supportedSigma b B := by
  apply iSup_le
  intro f
  exact le_iSup_of_le (⟨f, supported_mono hA hB hAB f.property⟩ : supported (H := H) B) le_rfl

/-- The source natural past filtration, before adjoining ambient null sets. -/
def rawFiltration :
    Filtration ℝ (inferInstance : MeasurableSpace (IsonormalConstruction.Sample ι)) where
  seq t := supportedSigma b (Iic t)
  mono' _ _ h := supportedSigma_mono b measurableSet_Iic measurableSet_Iic (Iic_subset_Iic.mpr h)
  le' t := supportedSigma_le b (Iic t)

/-- The natural filtration completed by every ambient null event, as in the source definition. -/
def filtration : Filtration ℝ (inferInstance : MeasurableSpace (IsonormalConstruction.Sample ι)) :=
  PAM.IndependenceCompletion.augmentFiltration (rawFiltration b) (IsonormalConstruction.law ι)

/-- Every time slice contains every ambient null set. -/
theorem measurableSet_filtration_of_null (t : ℝ) (N : Set (IsonormalConstruction.Sample ι))
    (hN : IsonormalConstruction.law ι N = 0) : MeasurableSet[filtration b t] N :=
  PAM.IndependenceCompletion.measurableSet_augment_of_null _ hN

/-- Completion is exactly adjoining events a.e. equal to raw past events. -/
theorem measurableSet_filtration_iff (t : ℝ) (S : Set (IsonormalConstruction.Sample ι)) :
    MeasurableSet[filtration b t] S ↔ ∃ T, MeasurableSet[supportedSigma b (Iic t)] T ∧
      S =ᵐ[IsonormalConstruction.law ι] T := Iff.rfl

/-- Every past-supported actual noise observable is measurable in the completed natural past. -/
theorem measurable_noise_past (t : ℝ) (f : Space H) (hf : f ∈ supported (Iic t)) :
    Measurable[filtration b t] (noise b f : IsonormalConstruction.Sample ι → ℝ) := by
  apply Measurable.of_comap_le
  exact (le_iSup_of_le (⟨f, hf⟩ : supported (H := H) (Iic t)) le_rfl).trans
    (PAM.IndependenceCompletion.le_augment (supportedSigma b (Iic t)))

/-- Noise strictly after t is independent of the completed source past at t. -/
theorem past_future_independent (t : ℝ) :
    Indep (filtration b t) (supportedSigma b (Ioi t)) (IsonormalConstruction.law ι) :=
  PAM.IndependenceCompletion.indep_augment_left
    (independent_supportedSigma b measurableSet_Iic measurableSet_Ioi (Iic_disjoint_Ioi le_rfl))

/-- Independence survives adjoining all ambient null events on both temporal fields. -/
theorem completed_supported_independent {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : Disjoint A B) :
    Indep (PAM.IndependenceCompletion.augment (supportedSigma b A) (IsonormalConstruction.law ι))
      (PAM.IndependenceCompletion.augment (supportedSigma b B) (IsonormalConstruction.law ι))
      (IsonormalConstruction.law ι) :=
  PAM.IndependenceCompletion.indep_augment (independent_supportedSigma b hA hB hAB)

end BCCK.TemporalNoise
