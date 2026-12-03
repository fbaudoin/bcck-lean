module
public import BCCK.ContinuousHilbertNoise
public import PAM.SpatialNoiseFiltration

/-! # Given original isonormal noise on an arbitrary complete probability space

All random variables remain on the given original sample space. Its source
isonormal fields derive an actual L² isometry and the generic interval-noise
record. The source past uses every supported original W test and ambient null
sets. Equality with the interval-generated past is a later density theorem.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.IsonormalData

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)

/-- Exact source isonormal data, with linearity as original random-variable a.e. identities. -/
structure Data where
  W : TemporalNoise.Space H → Ω → ℝ
  measurable : ∀ f, Measurable (W f)
  gaussian : IsGaussianProcess W P
  centered : ∀ f, (∫ ω, W f ω ∂P) = 0
  pairing : ∀ f g, (∫ ω, W f ω * W g ω ∂P) = inner ℝ f g
  add_ae : ∀ f g, W (f + g) =ᵐ[P] W f + W g
  smul_ae : ∀ (a : ℝ) f, W (a • f) =ᵐ[P] a • W f

namespace Data
variable {H Ω P} (D : Data H Ω P)

/-- Every given original observable is genuinely square integrable by its Gaussian law. -/
theorem memLp (f : TemporalNoise.Space H) : MemLp (D.W f) 2 P :=
  (D.gaussian.hasGaussianLaw_eval f).memLp_two

/-- Actual L² class of the original observable, with no probability-space replacement. -/
def noise (f : TemporalNoise.Space H) : Lp ℝ 2 P := (D.memLp f).toLp (D.W f)

/-- Chosen L² representatives retain the original W observable a.e. -/
theorem noise_ae (f : TemporalNoise.Space H) : D.noise f =ᵐ[P] D.W f := MemLp.coeFn_toLp _

/-- Exact original inner products follow from the original source covariance pairing. -/
theorem inner_noise (f g : TemporalNoise.Space H) : inner ℝ (D.noise f) (D.noise g) = inner ℝ f g := by
  rw [PAM.L2Pairing.inner_eq_integral_mul]
  exact (integral_congr_ae ((D.noise_ae f).mul (D.noise_ae g))).trans (D.pairing f g)

/-- Source a.e. linearity descends to an actual original L² linear map. -/
def linear : TemporalNoise.Space H →ₗ[ℝ] Lp ℝ 2 P where
  toFun := D.noise
  map_add' f g := by
    apply Lp.ext
    exact (D.noise_ae (f + g)).trans ((D.add_ae f g).trans
      (((D.noise_ae f).add (D.noise_ae g)).symm.trans (Lp.coeFn_add (D.noise f) (D.noise g)).symm))
  map_smul' a f := by
    apply Lp.ext
    exact (D.noise_ae (a • f)).trans ((D.smul_ae a f).trans
      (((D.noise_ae f).const_smul a).symm.trans (Lp.coeFn_smul a (D.noise f)).symm))

/-- The actual original isonormal L² isometry is derived, never supplied as a target premise. -/
def isometry : TemporalNoise.Space H →ₗᵢ[ℝ] Lp ℝ 2 P where
  __ := D.linear
  norm_map' f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact D.inner_noise f f

/-- Derived L² noise retains the full original joint Gaussian law. -/
theorem gaussian_noise : IsGaussianProcess (fun f => (D.noise f : Ω → ℝ)) P :=
  D.gaussian.congr (fun f => (D.noise_ae f).symm)

/-- Actual generic interval noise on the SAME original Ω/P, indexed by genuine Hilbert vectors. -/
def indexedNoise [CompleteSpace H] : PAM.IntrinsicSimpleIntegral.Noise Ω H P where
  W t v := D.W (ElementaryTemporalIntegral.interval 0 t v)
  covariance := inner ℝ
  measurable t v := D.measurable (ElementaryTemporalIntegral.interval 0 t v)
  gaussian := D.gaussian.comp_right (fun q : ℝ≥0 × H => ElementaryTemporalIntegral.interval 0 q.1 q.2)
  centered t v := D.centered (ElementaryTemporalIntegral.interval 0 t v)
  moment s t v w := (D.pairing _ _).trans (ContinuousHilbertNoise.inner_initial_intervals s t v w)

/-- Literal all-test source noise sigma algebra for an actual temporal support. -/
@[instance_reducible]
def supportedSigma (A : Set ℝ) : MeasurableSpace Ω :=
  ⨆ f : TemporalNoise.supported (H := H) A, (inferInstance : MeasurableSpace ℝ).comap (D.W f)

/-- Every original supported observable is ambient measurable on the unchanged original space. -/
theorem supportedSigma_le (A : Set ℝ) : D.supportedSigma A ≤ (inferInstance : MeasurableSpace Ω) := by
  apply iSup_le
  intro f
  exact (D.measurable f).comap_le

/-- Original measurable support inclusion induces the exact noise-sigma inclusion. -/
theorem supportedSigma_mono {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : A ⊆ B) : D.supportedSigma A ≤ D.supportedSigma B := by
  apply iSup_le
  intro f
  exact le_iSup_of_le
    (⟨f, TemporalNoise.supported_mono hA hB hAB f.property⟩ : TemporalNoise.supported (H := H) B) le_rfl

/-- The actual source past before adjoining the original ambient null sets. -/
def rawFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) where
  seq t := D.supportedSigma (Iic (t : ℝ))
  mono' _ _ h := D.supportedSigma_mono measurableSet_Iic measurableSet_Iic
    (Iic_subset_Iic.mpr (show (_ : ℝ) ≤ _ from h))
  le' _ := D.supportedSigma_le _

variable [P.IsComplete]

/-- Exactly the original source null augmentation; no right-continuous enlargement. -/
def filtration : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) :=
  PAM.IndependenceCompletion.augmentFiltration D.rawFiltration P

instance : D.filtration.IsComplete P :=
  inferInstanceAs ((PAM.IndependenceCompletion.augmentFiltration D.rawFiltration P).IsComplete P)

/-- The source past really contains every ambient P-null event. -/
theorem measurableSet_filtration_of_null (t : ℝ≥0) (A : Set Ω) (hA : P A = 0) :
    MeasurableSet[D.filtration t] A :=
  PAM.IndependenceCompletion.measurableSet_augment_of_null _ hA

/-- Exact source completion, characterized by a.e. equality with an all-test raw past event. -/
theorem measurableSet_filtration_iff (t : ℝ≥0) (A : Set Ω) :
    MeasurableSet[D.filtration t] A ↔ ∃ B, MeasurableSet[D.supportedSigma (Iic (t : ℝ))] B ∧ A =ᵐ[P] B := Iff.rfl

/-- Every given original past-supported W observable is measurable in that actual past. -/
theorem measurable_noise_past (t : ℝ≥0) (f : TemporalNoise.Space H)
    (hf : f ∈ TemporalNoise.supported (Iic (t : ℝ))) : Measurable[D.filtration t] (D.W f) := by
  apply Measurable.of_comap_le
  have hraw : MeasurableSpace.comap (D.W f) (inferInstance : MeasurableSpace ℝ) ≤
      D.supportedSigma (Iic (t : ℝ)) :=
    le_iSup_of_le (⟨f, hf⟩ : TemporalNoise.supported (H := H) (Iic (t : ℝ))) le_rfl
  exact hraw.trans (PAM.IndependenceCompletion.le_augment _)

/-- The original interval coordinates are actually adapted to the all-supported-tests source past. -/
theorem measurable_indexedNoise_past [CompleteSpace H] (t : ℝ≥0) (v : H) :
    Measurable[D.filtration t] (D.indexedNoise.W t v) := by
  apply D.measurable_noise_past
  exact TemporalNoise.supported_mono measurableSet_Ioc measurableSet_Iic
    (fun _ hs => hs.2) (ElementaryTemporalIntegral.interval_supported 0 t v)

/-- The generic interval-generated completed natural past is contained in the source all-test past.
The reverse inclusion remains the genuine supported-density/intertwining obligation. -/
theorem indexedNatural_le [CompleteSpace H] :
    PAM.SpatialNoiseFiltration.completedNatural D.indexedNoise.W D.indexedNoise.measurable P ≤ D.filtration := by
  apply PAM.IndependenceCompletion.augmentFiltration_le
  exact PAM.SpatialNoiseFiltration.natural_le D.indexedNoise.W D.indexedNoise.measurable D.filtration
    (fun t v => D.measurable_indexedNoise_past t v)

end Data
end BCCK.IsonormalData
