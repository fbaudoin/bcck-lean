module
public import BCCK.RieszSobolev
public import BCCK.IsometricTemporalSeparation

/-! # The literal covariance-null relation and the original separable noise powers -/

@[expose] public section
open MeasureTheory Set TopologicalSpace
open scoped ENNReal
noncomputable section
set_option quotPrecheck false

namespace BCCK.SourceCovarianceFoundations

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (heat : SourceHeatKernelProperties.Properties μ p)
  (γ : ℝ) (hγ : 0 < γ)

local notation "E" => RieszSobolev.TestSpace μ γ p heat.measurable
local notation "J" => RieszSobolev.transform μ γ p heat.measurable
local notation "Q" => SobolevCompletion.NullQuotient J
local notation "A" => RieszSobolev.embed μ γ p heat.measurable

include heat in
/-- Zero is an original test in the full admissible space. -/
theorem admissible_zero : AdmissibleTests.Admissible μ (RieszKernel.kernel γ p)
    (0 : X → ℝ) := (RieszSobolev.TestSpace μ γ p heat.measurable).zero_mem

include heat in
/-- The sum of actual full-covariance tests remains in that same admissible class. -/
theorem admissible_add {f g : X → ℝ}
    (hf : AdmissibleTests.Admissible μ (RieszKernel.kernel γ p) f)
    (hg : AdmissibleTests.Admissible μ (RieszKernel.kernel γ p) g) :
    AdmissibleTests.Admissible μ (RieszKernel.kernel γ p) (f+g) :=
  (RieszSobolev.TestSpace μ γ p heat.measurable).add_mem hf hg

include heat in
/-- Every real scalar multiple remains in the original admissible class. -/
theorem admissible_smul (a : ℝ) {f : X → ℝ}
    (hf : AdmissibleTests.Admissible μ (RieszKernel.kernel γ p) f) :
    AdmissibleTests.Admissible μ (RieszKernel.kernel γ p) (a • f) :=
  (RieszSobolev.TestSpace μ γ p heat.measurable).smul_mem a hf

/-- The paper's actual null relation uses the original singular covariance of the difference. -/
def covarianceNull (f g : E) : Prop :=
  (∫ y, ∫ z, ((f-g : E) : X → ℝ) y * ((f-g : E) : X → ℝ) z *
    (RieszKernel.kernel (2*γ) p y z).toReal ∂μ ∂μ) = 0

include hγ in
/-- The null relation is exactly equality of the original equivalence classes. -/
theorem null_iff (f g : E) : covarianceNull μ p heat γ f g ↔ A f = A g :=
  (RieszSobolev.embed_eq_iff_covariance_null μ γ p heat.measurable hγ heat.nonneg
    heat.symmetric heat.chapman f g).symm

include hγ in
/-- The literal source covariance-null relation is an equivalence relation. -/
theorem null_equivalence : Equivalence (covarianceNull μ p heat γ) where
  refl f := (null_iff μ p heat γ hγ f f).2 rfl
  symm h := (null_iff μ p heat γ hγ _ _).2 ((null_iff μ p heat γ hγ _ _).1 h).symm
  trans h₁ h₂ := (null_iff μ p heat γ hγ _ _).2
    (((null_iff μ p heat γ hγ _ _).1 h₁).trans ((null_iff μ p heat γ hγ _ _).1 h₂))

include hγ in
/-- The literal null relation is compatible with both real vector operations. -/
theorem null_vector_operations (f f' g g' : E) (a : ℝ)
    (hf : covarianceNull μ p heat γ f f') (hg : covarianceNull μ p heat γ g g') :
    covarianceNull μ p heat γ (f+g) (f'+g') ∧ covarianceNull μ p heat γ (a • f) (a • f') := by
  have he := (null_iff μ p heat γ hγ _ _).1 hf
  have hg' := (null_iff μ p heat γ hγ _ _).1 hg
  constructor
  · apply (null_iff μ p heat γ hγ _ _).2
    rw [map_add,map_add,he,hg']
  · apply (null_iff μ p heat γ hγ _ _).2
    rw [map_smul,map_smul,he]

/-- The inner product of the actual null quotient is given by its isometric realization. -/
def quotientPair (f g : Q) : ℝ :=
  inner ℝ ((PAM.SimpleIntegralCompletion.quotientIntegral J) f)
    ((PAM.SimpleIntegralCompletion.quotientIntegral J) g)

include hγ in
/-- The original scalar covariance descends to the actual quotient representative-independently. -/
theorem quotientPair_mk (f g : E) :
    quotientPair μ p heat γ (SeparationQuotient.mk (X := PAM.SimpleIntegralCompletion.Presented J) f)
      (SeparationQuotient.mk (X := PAM.SimpleIntegralCompletion.Presented J) g) =
      ∫ y, ∫ z, (f : X → ℝ) y * (g : X → ℝ) z *
        (RieszKernel.kernel (2*γ) p y z).toReal ∂μ ∂μ :=
  RieszSobolev.inner_transform μ γ p heat.measurable hγ heat.nonneg heat.symmetric heat.chapman f g

/-- The descended form is bilinear on the actual real quotient. -/
theorem quotientPair_bilinear (a : ℝ) (f g h : Q) :
    quotientPair μ p heat γ (a • f+g) h =
      a*quotientPair μ p heat γ f h+quotientPair μ p heat γ g h ∧
    quotientPair μ p heat γ f (a • g+h) =
      a*quotientPair μ p heat γ f g+quotientPair μ p heat γ f h := by
  constructor
  · simp only [quotientPair,map_add,map_smul,inner_add_left,inner_smul_left,conj_trivial]
  · simp only [quotientPair,map_add,map_smul,inner_add_right,inner_smul_right]

/-- The descended form is positive definite on the actual null quotient. -/
theorem quotientPair_positive (f : Q) :
    0 ≤ quotientPair μ p heat γ f f ∧ (quotientPair μ p heat γ f f = 0 ↔ f = 0) := by
  unfold quotientPair
  rw [real_inner_self_eq_norm_sq,(PAM.SimpleIntegralCompletion.quotientIntegral J).norm_map]
  exact ⟨sq_nonneg _,by rw [sq_eq_zero_iff,norm_eq_zero]⟩

variable [MeasurableSpace.CountablyGenerated X]

/-- The dense countable family can be selected from the actual original admissible tests. -/
theorem countable_admissible_dense :
    ∃ S : Set E, S.Countable ∧ Dense (A '' S) := by
  classical
  have h : Dense (Set.range A) := RieszSobolev.denseRange_embed μ γ p heat.measurable
  obtain ⟨D,hD,hDc,hDd⟩ := h.exists_countable_dense_subset
  have : Countable D := hDc.to_subtype
  have hnear : ∀ x : D, ∃ f : E, A f = x.val := fun x ↦ hD x.property
  choose f hf using hnear
  refine ⟨Set.range f, Set.countable_range _, hDd.mono ?_⟩
  intro x hx
  exact ⟨f ⟨x,hx⟩, Set.mem_range_self _, hf ⟨x,hx⟩⟩

end BCCK.SourceCovarianceFoundations

namespace BCCK.SourceCovarianceFoundations

open PAM.OrderedWienerTensor

universe u
variable {X H : Type u} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
  (μ : Measure X) [SigmaFinite μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem countablyGenerated_finPi (Y : Type*) [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] (n : ℕ) :
    MeasurableSpace.CountablyGenerated (Fin n → Y) := by
  let S := MeasurableSpace.countableGeneratingSet Y
  let F := fun i : Fin n ↦ (fun w : Fin n → Y ↦ w i)
  have hS : S.Countable := MeasurableSpace.countable_countableGeneratingSet
  refine ⟨⋃ i, (Set.preimage (F i)) '' S, Set.countable_iUnion (fun _ ↦ hS.image _),?_⟩
  change (⨆ i, MeasurableSpace.comap (F i) inferInstance) = _
  apply le_antisymm
  · apply iSup_le
    intro i
    calc
      _ = MeasurableSpace.comap (F i) (MeasurableSpace.generateFrom S) := by
        rw [show MeasurableSpace.generateFrom S = (inferInstance : MeasurableSpace Y) from
          MeasurableSpace.generateFrom_countableGeneratingSet]
      _ = _ := MeasurableSpace.comap_generateFrom
      _ ≤ _ := MeasurableSpace.generateFrom_mono (subset_iUnion (fun j : Fin n ↦ Set.preimage (F j) '' S) i)
  · apply MeasurableSpace.generateFrom_le
    intro U hU
    obtain ⟨i,hi⟩ := mem_iUnion.mp hU
    obtain ⟨V,hV,rfl⟩ := hi
    exact (le_iSup (fun i ↦ MeasurableSpace.comap (F i) inferInstance) i) _
      (MeasurableSpace.measurableSet_comap.mpr ⟨V,MeasurableSpace.measurableSet_countableGeneratingSet hV,rfl⟩)

/-- Both the actual noise time space and all finite deterministic tensor powers are separable
for the original white spatial identity and every original Riesz spatial realization. -/
theorem separable_powers (J : H →ₗᵢ[ℝ] Lp ℝ 2 μ) :
    SeparableSpace (TemporalNoise.Space H) ∧
      ∀ n : ℕ, SeparableSpace (HilbertPower (TemporalNoise.Space H) n) := by
  have : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  have : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : SeparableSpace H := J.isometry.isEmbedding.separableSpace
  refine ⟨TemporalNoise.separable_space (H := H),?_⟩
  intro n
  have : MeasurableSpace.CountablyGenerated (Fin n → ℝ) := countablyGenerated_finPi ℝ n
  have : MeasurableSpace.CountablyGenerated (Fin n → X) := countablyGenerated_finPi X n
  exact (IsometricTemporalSeparation.separated μ J n).isometry.isEmbedding.separableSpace

end BCCK.SourceCovarianceFoundations
