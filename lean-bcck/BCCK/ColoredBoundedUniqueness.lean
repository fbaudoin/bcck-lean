module
public import BCCK.ColoredMildCompetitor
public import BCCK.ColoredCompetitorConstruction
public import BCCK.SpatialChaosProjection
public import BCCK.ColoredHeatPhysicalTarget
public import BCCK.ColoredHeatPriorPotential

/-! # Colored mild uniqueness in the locally bounded second-moment class

Scope decision of 2026-12-02 (option 1): Def. `def:mild-PAM-solution` is amended by
`sup_{(t,x) ∈ (0,T] × X} E[u(t,x)^2] < ∞` for every `T`. Within this class, any two
positive-order mild solutions on the same original noise have the same Wiener chaos
coefficients at every fixed parameter, hence agree almost surely.

The only new analytic input is the exchange of the scalar chaos projection with the
signed Riesz–heat potential, which the bound licenses through Fubini.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace BCCK.ColoredBoundedUniqueness

/-! ## Generic Fubini exchange -/
section Generic
variable {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω]
  {μ : Measure Y} [SigmaFinite μ] {P : Measure Ω} [IsProbabilityMeasure P]

theorem abs_mul_le_half_sq (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

theorem integrable_weight_mul (w : Y → ℝ) (hw : Integrable w μ)
    (u : Y × Ω → ℝ) (hu : Measurable u) (M : ℝ)
    (hmem : ∀ y, MemLp (fun ω ↦ u (y,ω)) 2 P)
    (hM : ∀ y, ∫ ω, u (y,ω) ^ 2 ∂P ≤ M)
    (H : Ω → ℝ) (hH : MemLp H 2 P) :
    Integrable (fun q : Y × Ω ↦ w q.1 * u q * H q.2) (μ.prod P) := by
  have hmeas : AEStronglyMeasurable (fun q : Y × Ω ↦ w q.1 * u q * H q.2) (μ.prod P) :=
    (hw.aestronglyMeasurable.comp_fst.mul hu.aestronglyMeasurable).mul
      hH.aestronglyMeasurable.comp_snd
  have hH2 := hH.integrable_sq
  have hfib : ∀ y, Integrable (fun ω ↦ u (y,ω) * H ω) P := by
    intro y
    refine Integrable.mono' (g := fun ω ↦ (u (y,ω) ^ 2 + H ω ^ 2) / 2) ?_ ?_ ?_
    · exact ((hmem y).integrable_sq.add hH2).div_const 2
    · exact (hmem y).aestronglyMeasurable.mul hH.aestronglyMeasurable
    · exact Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_mul_le_half_sq _ _
  have hbound : ∀ y, ∫ ω, ‖w y * u (y,ω) * H ω‖ ∂P ≤
      |w y| * ((M + ∫ ω, H ω ^ 2 ∂P) / 2) := by
    intro y
    have h1 : ∫ ω, ‖w y * u (y,ω) * H ω‖ ∂P = |w y| * ∫ ω, |u (y,ω) * H ω| ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      simp only [Real.norm_eq_abs, mul_assoc, abs_mul]
    have h2 : ∫ ω, |u (y,ω) * H ω| ∂P ≤ ∫ ω, (u (y,ω) ^ 2 + H ω ^ 2) / 2 ∂P :=
      integral_mono (hfib y).abs (((hmem y).integrable_sq.add hH2).div_const 2)
        (fun ω ↦ abs_mul_le_half_sq _ _)
    have h3 : ∫ ω, (u (y,ω) ^ 2 + H ω ^ 2) / 2 ∂P =
        ((∫ ω, u (y,ω) ^ 2 ∂P) + ∫ ω, H ω ^ 2 ∂P) / 2 := by
      rw [integral_div, integral_add (hmem y).integrable_sq hH2]
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [h3] at h2
    linarith [hM y]
  refine (integrable_prod_iff hmeas).2 ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
  · exact ((hfib y).const_mul (w y)).congr
      (Eventually.of_forall fun ω ↦ by simp only [mul_assoc])
  · refine Integrable.mono' (hw.abs.mul_const ((M + ∫ ω, H ω ^ 2 ∂P) / 2))
      hmeas.norm.integral_prod_right' ?_
    exact Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact hbound y

theorem integral_potential_mul (w : Y → ℝ) (hw : Integrable w μ)
    (u : Y × Ω → ℝ) (hu : Measurable u) (M : ℝ)
    (hmem : ∀ y, MemLp (fun ω ↦ u (y,ω)) 2 P)
    (hM : ∀ y, ∫ ω, u (y,ω) ^ 2 ∂P ≤ M)
    (H : Ω → ℝ) (hH : MemLp H 2 P) :
    ∫ ω, (∫ y, w y * u (y,ω) ∂μ) * H ω ∂P = ∫ y, w y * ∫ ω, u (y,ω) * H ω ∂P ∂μ := by
  have hi := integrable_weight_mul w hw u hu M hmem hM H hH
  calc ∫ ω, (∫ y, w y * u (y,ω) ∂μ) * H ω ∂P
      = ∫ ω, ∫ y, w y * u (y,ω) * H ω ∂μ ∂P := by
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        exact (integral_mul_const (H ω) _).symm
    _ = ∫ y, ∫ ω, w y * u (y,ω) * H ω ∂P ∂μ :=
        (integral_integral_swap (f := fun y ω ↦ w y * u (y,ω) * H ω) hi).symm
    _ = ∫ y, w y * ∫ ω, u (y,ω) * H ω ∂P ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        simp only [mul_assoc]
        exact integral_const_mul (w y) _

theorem real_inner_eq_integral (f g : Lp ℝ 2 P) :
    inner ℝ f g = ∫ ω, f ω * g ω ∂P := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  exact Real.inner_apply _ _

/-- Pairing a self-adjoint operator image of a signed potential with any test. -/
theorem inner_operator_potential (L : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P)
    (hL : ∀ F G, inner ℝ (L F) G = inner ℝ F (L G))
    (w : Y → ℝ) (hw : Integrable w μ)
    (u : Y × Ω → ℝ) (hu : Measurable u) (M : ℝ)
    (hmem : ∀ y, MemLp (fun ω ↦ u (y,ω)) 2 P)
    (hM : ∀ y, ∫ ω, u (y,ω) ^ 2 ∂P ≤ M)
    (N : Y → Lp ℝ 2 P) (hN : ∀ y, (N y : Ω → ℝ) =ᵐ[P] fun ω ↦ u (y,ω))
    (F : Lp ℝ 2 P) (hF : (F : Ω → ℝ) =ᵐ[P] fun ω ↦ ∫ y, w y * u (y,ω) ∂μ)
    (G : Lp ℝ 2 P) :
    inner ℝ (L F) G = ∫ y, w y * inner ℝ (L (N y)) G ∂μ := by
  have hH : MemLp (L G : Ω → ℝ) 2 P := Lp.memLp (L G)
  rw [hL]
  calc inner ℝ F (L G) = ∫ ω, F ω * (L G) ω ∂P := real_inner_eq_integral F (L G)
    _ = ∫ ω, (∫ y, w y * u (y,ω) ∂μ) * (L G) ω ∂P :=
        integral_congr_ae (hF.mono fun ω h ↦ by simp only [h])
    _ = ∫ y, w y * ∫ ω, u (y,ω) * (L G) ω ∂P ∂μ :=
        integral_potential_mul w hw u hu M hmem hM (L G) hH
    _ = ∫ y, w y * inner ℝ (L (N y)) G ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [hL, real_inner_eq_integral]
        congr 1
        exact integral_congr_ae ((hN y).mono fun ω h ↦ by simp only [h])

theorem integral_sq_eq_norm_sq (f : Ω → ℝ) (V : Lp ℝ 2 P)
    (h : f =ᵐ[P] V) : ∫ ω, f ω ^ 2 ∂P = ‖V‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, real_inner_eq_integral]
  exact integral_congr_ae (h.mono fun ω h ↦ by simp only [h, sq])

end Generic

/-! ## The original colored competitors -/
section Colored
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2 * γ < r) (hC : 0 ≤ C)
  (u₀ : X → ℝ) (β : ℝ)
  {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable)))

local notation "RK" => RieszKernel.kernel γ p
local notation "hRK" => RieszKernel.measurable γ p k.measurable
local notation "ν" => PAM.HilbertStepEnergy.timeMeasure
local notation "J" => RieszSobolev.realization μ γ p k.measurable
local notation "Proj" => ScalarChaosProjection.projection D basis

/-- The amended source class: locally-in-time uniformly bounded second moments. -/
def Bounded (s : ColoredMildCompetitor.Solution μ p k.measurable γ D basis u₀ β) : Prop :=
  ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ x,
    ∫ ω, s.value ((t,x),ω) ^ 2 ∂P ≤ M

/-- The actual predictable target of a competitor at a fixed terminal parameter. -/
def target (s : ColoredMildCompetitor.Solution μ p k.measurable γ D basis u₀ β)
    (T : ℝ≥0) (x : X) : GivenChronologicalCreation.Target D :=
  ColoredScalarTerms.target basis (ColoredMildCompetitor.term μ p k.measurable γ D s.toField T x)

/-- The literal Riesz–heat weight of the strict heat cutoff. -/
def weight (T : ℝ≥0) (x : X) (t : ℝ≥0) (z y : X) : ℝ :=
  if 0 < t ∧ t < T then (RK z y).toReal * p ((T : ℝ) - (t : ℝ)) x y else 0

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem physical_eq (s : ColoredMildCompetitor.Solution μ p k.measurable γ D basis u₀ β)
    (T : ℝ≥0) (x : X) (t : ℝ≥0) (ω : Ω) (z : X) :
    ColoredScalarTerms.physical
        (ColoredMildCompetitor.term μ p k.measurable γ D s.toField T x) ((t,ω),z) =
      ∫ y, weight p γ T x t z y * s.value ((t,y),ω) ∂μ := by
  simp only [ColoredScalarTerms.physical, ColoredScalarProduct.physical,
    WhiteScalarProduct.timeMap, AdmissibleJointFields.physical, AdmissiblePotential.potential,
    ColoredMildCompetitor.term, ColoredMildCompetitor.integrand, AdditiveHeatConvolution.kernel,
    weight, Real.toNNReal_coe, Set.mem_Ioo, NNReal.coe_pos, NNReal.coe_lt_coe]
  by_cases h1 : 0 < t ∧ t < T
  · simp only [h1.1, h1.2, h1.2.le, and_self, ↓reduceIte, mul_assoc]
  · simp only [h1, ↓reduceIte, mul_zero, zero_mul, integral_zero, ite_self]

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem read_sections (s : ColoredMildCompetitor.Solution μ p k.measurable γ D basis u₀ β)
    (T : ℝ≥0) (x : X) :
    ∀ᵐ q ∂(ν).prod μ,
      (GivenSpatialTimeSections.read μ J D (target μ p k γ u₀ β D basis s T x).val q
        : Ω → ℝ) =ᵐ[P]
      (fun ω ↦ ∫ y, weight p γ T x q.1 q.2 y * s.value ((q.1,y),ω) ∂μ) := by
  have helper := ColoredScalarTermSections.target_sections μ hRK D basis
    (ColoredMildCompetitor.term μ p k.measurable γ D s.toField T x)
  simp (config := {instances := true}) only [ColoredRandomizedPrior.realInner_eq] at helper ⊢
  filter_upwards [helper] with q hq
  exact hq.trans (Eventually.of_forall fun ω ↦
    physical_eq μ p k γ u₀ β D basis s T x q.1 ω q.2)

include k hu hγ hγr hC in
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem integrable_weight (T : ℝ≥0) (x : X) (t : ℝ≥0) (z : X) :
    Integrable (weight p γ T x t z) μ := by
  by_cases h1 : 0 < t ∧ t < T
  · have hpos : 0 < (T : ℝ) - (t : ℝ) := sub_pos.2 (by exact_mod_cast h1.2)
    refine (ColoredHeatPriorPotential.integrable_spatialWeight μ p k r C hu γ hγ hγr hC 1
      ((T : ℝ) - (t : ℝ)) hpos x z).congr (Eventually.of_forall fun y ↦ ?_)
    simp only [ColoredHeatPriorPotential.spatialWeight, weight, h1, and_self, ↓reduceIte,
      one_mul]
  · have h0 : weight p γ T x t z = fun _ ↦ 0 := by
      funext y
      simp only [weight, h1, ↓reduceIte]
    rw [h0]
    exact integrable_zero _ _ _

include hu hγ hγr hC in
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- The scalar chaos projection of the physical reader is the weighted integral of
the projected competitor values, tested against every sample class. -/
theorem inner_projection_read
    (s : ColoredMildCompetitor.Solution μ p k.measurable γ D basis u₀ β)
    (hs : Bounded μ p k γ u₀ β D basis s) (n : ℕ) (T : ℝ≥0) (x : X) :
    letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    ∀ᵐ q ∂(ν).prod μ, ∀ G : Lp ℝ 2 P,
      inner ℝ (Proj n (GivenSpatialTimeSections.read μ J D
        (target μ p k γ u₀ β D basis s T x).val q)) G =
      ∫ y, weight p γ T x q.1 q.2 y *
        inner ℝ (Proj n (ColoredMildCompetitor.noiseValue μ p k.measurable γ D basis u₀ β
          s q.1 y).val) G ∂μ := by
  letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  obtain ⟨M, hM⟩ := hs T
  filter_upwards [read_sections μ p k γ u₀ β D basis s T x] with q hq
  intro G
  obtain ⟨t, z⟩ := q
  by_cases h1 : 0 < t ∧ t < T
  · exact inner_operator_potential (Proj n)
      (ScalarChaosProjection.inner_projection_left_eq_right D basis n)
      (weight p γ T x t z) (integrable_weight μ p k r C hu γ hγ hγr hC T x t z)
      (fun q' : X × Ω ↦ s.value ((t,q'.1),q'.2))
      (s.measurable_value.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
      M (fun y ↦ ColoredMildCompetitor.memLp_value μ p k.measurable γ D basis u₀ β s t y)
      (fun y ↦ hM t h1.1 h1.2.le y)
      (fun y ↦ (ColoredMildCompetitor.noiseValue μ p k.measurable γ D basis u₀ β s t y).val)
      (fun y ↦ ColoredMildCompetitor.noiseValue_ae μ p k.measurable γ D basis u₀ β s t y)
      _ hq G
  · have hw : ∀ y, weight p γ T x t z y = 0 := fun y ↦ by simp only [weight, h1, ↓reduceIte]
    have hz : GivenSpatialTimeSections.read μ J D
        (target μ p k γ u₀ β D basis s T x).val (t,z) = 0 := by
      have h0 : (fun ω ↦ ∫ y, weight p γ T x t z y * s.value ((t,y),ω) ∂μ) =
          fun _ ↦ (0 : ℝ) := by
        funext ω
        simp only [hw, zero_mul, integral_zero]
      apply Lp.ext
      refine hq.trans ?_
      rw [h0]
      exact (Lp.coeFn_zero _ _ _).symm
    rw [hz, map_zero, inner_zero_left]
    simp only [hw, zero_mul, integral_zero]

include hu hγ hγr hC in
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem projection_read_eq
    (s₁ s₂ : ColoredMildCompetitor.Solution μ p k.measurable γ D basis u₀ β)
    (h₁ : Bounded μ p k γ u₀ β D basis s₁) (h₂ : Bounded μ p k γ u₀ β D basis s₂)
    (n : ℕ) (T : ℝ≥0) (x : X)
    (heq : ∀ (t : ℝ≥0) (y : X),
      Proj n (ColoredMildCompetitor.noiseValue μ p k.measurable γ D basis u₀ β s₁ t y).val =
      Proj n (ColoredMildCompetitor.noiseValue μ p k.measurable γ D basis u₀ β s₂ t y).val) :
    letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    (Proj n).compLpL 2 ((ν).prod μ)
        (GivenSpatialTimeSections.read μ J D (target μ p k γ u₀ β D basis s₁ T x).val) =
      (Proj n).compLpL 2 ((ν).prod μ)
        (GivenSpatialTimeSections.read μ J D (target μ p k γ u₀ β D basis s₂ T x).val) := by
  letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  apply Lp.ext
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (Proj n)
      (GivenSpatialTimeSections.read μ J D (target μ p k γ u₀ β D basis s₁ T x).val),
    ContinuousLinearMap.coeFn_compLpL (Proj n)
      (GivenSpatialTimeSections.read μ J D (target μ p k γ u₀ β D basis s₂ T x).val),
    inner_projection_read μ p k r C hu γ hγ hγr hC u₀ β D basis s₁ h₁ n T x,
    inner_projection_read μ p k r C hu γ hγ hγr hC u₀ β D basis s₂ h₂ n T x] with q a b c d
  rw [a, b]
  exact ext_inner_right ℝ fun G ↦ by rw [c G, d G]; simp only [heq]

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- Generic step: equal physical projections give equal vector projections. -/
theorem vector_projection_eq_of_read (n : ℕ) (t₁ t₂ : GivenChronologicalCreation.Target D)
    (h : letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
      (Proj n).compLpL 2 ((ν).prod μ) (GivenSpatialTimeSections.read μ J D t₁.val) =
      (Proj n).compLpL 2 ((ν).prod μ) (GivenSpatialTimeSections.read μ J D t₂.val)) :
    VectorChaosProjection.projection D basis n
        ⟨ChronologicalDivergenceSeries.reading D t₁, PredictableVectorNoise.reading_mem D basis t₁⟩ =
      VectorChaosProjection.projection D basis n
        ⟨ChronologicalDivergenceSeries.reading D t₂, PredictableVectorNoise.reading_mem D basis t₂⟩ := by
  letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have e₁ := SpatialChaosProjection.operator_target μ J D basis n t₁
  have e₂ := SpatialChaosProjection.operator_target μ J D basis n t₂
  dsimp only at e₁ e₂ h
  have hR := e₁.symm.trans (h.trans e₂)
  have h' := (GivenSpatialTimeSections.read μ J D).injective hR
  have h'' := (OriginalTemporalFubini.equivalence
    (H := RieszSobolev.Sobolev μ γ p k.measurable) P).symm.injective h'
  exact Subtype.ext h''

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem vector_eq_mk (s : ColoredMildCompetitor.Solution μ p k.measurable γ D basis u₀ β)
    (T : ℝ≥0) (x : X) :
    ColoredMildCompetitor.vector μ p k.measurable γ D basis u₀ β s T x =
      ⟨ChronologicalDivergenceSeries.reading D (target μ p k γ u₀ β D basis s T x),
        PredictableVectorNoise.reading_mem D basis (target μ p k γ u₀ β D basis s T x)⟩ := rfl

include hu hγ hγr hC in
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem vector_projection_eq
    (s₁ s₂ : ColoredMildCompetitor.Solution μ p k.measurable γ D basis u₀ β)
    (h₁ : Bounded μ p k γ u₀ β D basis s₁) (h₂ : Bounded μ p k γ u₀ β D basis s₂)
    (n : ℕ) (T : ℝ≥0) (x : X)
    (heq : ∀ (t : ℝ≥0) (y : X),
      Proj n (ColoredMildCompetitor.noiseValue μ p k.measurable γ D basis u₀ β s₁ t y).val =
      Proj n (ColoredMildCompetitor.noiseValue μ p k.measurable γ D basis u₀ β s₂ t y).val) :
    VectorChaosProjection.projection D basis n
        (ColoredMildCompetitor.vector μ p k.measurable γ D basis u₀ β s₁ T x) =
      VectorChaosProjection.projection D basis n
        (ColoredMildCompetitor.vector μ p k.measurable γ D basis u₀ β s₂ T x) :=
  (congrArg (VectorChaosProjection.projection D basis n)
      (vector_eq_mk μ p k γ u₀ β D basis s₁ T x)).trans
    ((vector_projection_eq_of_read μ p k γ D basis n _ _
        (projection_read_eq μ p k r C hu γ hγ hγr hC u₀ β D basis s₁ s₂ h₁ h₂ n T x heq)).trans
      (congrArg (VectorChaosProjection.projection D basis n)
        (vector_eq_mk μ p k γ u₀ β D basis s₂ T x)).symm)

include hu hγ hγr hC in
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- Bounded competitors have identical scalar chaos projections at every parameter. -/
theorem projection_eq
    (s₁ s₂ : ColoredMildCompetitor.Solution μ p k.measurable γ D basis u₀ β)
    (h₁ : Bounded μ p k γ u₀ β D basis s₁) (h₂ : Bounded μ p k γ u₀ β D basis s₂)
    (n : ℕ) : ∀ (T : ℝ≥0) (x : X),
      Proj n (ColoredMildCompetitor.noiseValue μ p k.measurable γ D basis u₀ β s₁ T x).val =
      Proj n (ColoredMildCompetitor.noiseValue μ p k.measurable γ D basis u₀ β s₂ T x).val := by
  induction n with
  | zero =>
    intro T x
    exact (ColoredMildCompetitor.coefficient_zero μ p k.measurable γ D basis u₀ β s₁ T x).trans
      (ColoredMildCompetitor.coefficient_zero μ p k.measurable γ D basis u₀ β s₂ T x).symm
  | succ n ih =>
    intro T x
    have hv := vector_projection_eq μ p k r C hu γ hγ hγr hC u₀ β D basis s₁ s₂ h₁ h₂ n T x ih
    refine (ColoredMildCompetitor.coefficient_succ μ p k.measurable γ D basis u₀ β s₁ n T x).trans
      (Eq.trans ?_
        (ColoredMildCompetitor.coefficient_succ μ p k.measurable γ D basis u₀ β s₂ n T x).symm)
    exact congrArg
      (fun v : (GaussianDivergence.divergence D basis).domain ↦
        β • (GaussianDivergence.divergence D basis v).val)
      (Subtype.ext (by simp only [hv]))

include hu hγ hγr hC in
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem noiseValue_eq
    (s₁ s₂ : ColoredMildCompetitor.Solution μ p k.measurable γ D basis u₀ β)
    (h₁ : Bounded μ p k γ u₀ β D basis s₁) (h₂ : Bounded μ p k γ u₀ β D basis s₂)
    (T : ℝ≥0) (x : X) :
    ColoredMildCompetitor.noiseValue μ p k.measurable γ D basis u₀ β s₁ T x =
      ColoredMildCompetitor.noiseValue μ p k.measurable γ D basis u₀ β s₂ T x := by
  apply Subtype.ext
  have hs₁ := ScalarChaosProjection.hasSum_projection_noise D basis
    (ColoredMildCompetitor.noiseValue μ p k.measurable γ D basis u₀ β s₁ T x)
  have hs₂ := ScalarChaosProjection.hasSum_projection_noise D basis
    (ColoredMildCompetitor.noiseValue μ p k.measurable γ D basis u₀ β s₂ T x)
  have hf : (fun n ↦ Proj n
      (ColoredMildCompetitor.noiseValue μ p k.measurable γ D basis u₀ β s₁ T x).val) =
      fun n ↦ Proj n
        (ColoredMildCompetitor.noiseValue μ p k.measurable γ D basis u₀ β s₂ T x).val :=
    funext fun n ↦ projection_eq μ p k r C hu γ hγ hγr hC u₀ β D basis s₁ s₂ h₁ h₂ n T x
  rw [hf] at hs₁
  exact hs₁.unique hs₂

include hu hγ hγr hC in
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- **Uniqueness (amended class).** Two positive-order mild solutions with locally bounded
second moments agree almost surely at every fixed parameter. -/
theorem unique
    (s₁ s₂ : ColoredMildCompetitor.Solution μ p k.measurable γ D basis u₀ β)
    (h₁ : Bounded μ p k γ u₀ β D basis s₁) (h₂ : Bounded μ p k γ u₀ β D basis s₂)
    (T : ℝ≥0) (x : X) :
    (fun ω ↦ s₁.value ((T,x),ω)) =ᵐ[P] (fun ω ↦ s₂.value ((T,x),ω)) := by
  have a := ColoredMildCompetitor.noiseValue_ae μ p k.measurable γ D basis u₀ β s₁ T x
  have b := ColoredMildCompetitor.noiseValue_ae μ p k.measurable γ D basis u₀ β s₂ T x
  rw [noiseValue_eq μ p k r C hu γ hγ hγr hC u₀ β D basis s₁ s₂ h₁ h₂ T x] at a
  exact a.symm.trans b

include hu hγ hγr hC in
/-- The constructed chaos solution (P089-03) lies in the amended class. -/
theorem constructed_bounded (hD : 0 < 1 + 2 * γ - r) (h₀ : Measurable u₀)
    (hb : MemLp u₀ ∞ μ) :
    Bounded μ p k γ u₀ β D basis
      (ColoredCompetitorConstruction.constructed μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis) := by
  letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  obtain ⟨ρ, hρ1, hκ⟩ := ColoredHeatDamping.exists_damping γ r C β 1 hD one_pos
  have hρ : 0 < ρ := by linarith
  have hκ₀ := ColoredHeatChainEnergy.lagConstant_nonneg r C γ hγ hγr hC β ρ hρ hD
  intro T
  refine ⟨(lpNorm u₀ ∞ μ) ^ 2 * Real.exp (ρ * T) *
    ∑' j : ℕ, (ColoredHeatChainEnergy.lagConstant γ r C ρ β) ^ j, ?_⟩
  intro t ht htT x
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  have hf := ColoredChaosJointField.field_ae μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis
    t htr x
  calc ∫ ω, (ColoredCompetitorConstruction.constructed μ p k r C hu γ hγ hγr hC hD
          u₀ h₀ hb β D basis).value ((t,x),ω) ^ 2 ∂P
      = ‖ColoredSourceChaosSum.value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis
          t htr x‖ ^ 2 := integral_sq_eq_norm_sq _ _ hf
    _ ≤ (lpNorm u₀ ∞ μ) ^ 2 * Real.exp (ρ * t) *
          ∑' j : ℕ, (ColoredHeatChainEnergy.lagConstant γ r C ρ β) ^ j :=
        ColoredSourceChaosSum.norm_value_sq_le μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis
          ρ hρ hκ t htr x
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (tsum_nonneg fun j ↦ pow_nonneg hκ₀ j)
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_left (by exact_mod_cast htT) hρ.le)

include hu hγ hγr hC in
/-- **Theorem A, existence and uniqueness (amended class).** -/
theorem exists_unique_bounded (hD : 0 < 1 + 2 * γ - r) (h₀ : Measurable u₀)
    (hb : MemLp u₀ ∞ μ) :
    ∃ s : ColoredMildCompetitor.Solution μ p k.measurable γ D basis u₀ β,
      Bounded μ p k γ u₀ β D basis s ∧
      ∀ s' : ColoredMildCompetitor.Solution μ p k.measurable γ D basis u₀ β,
        Bounded μ p k γ u₀ β D basis s' → ∀ (T : ℝ≥0) (x : X),
          (fun ω ↦ s'.value ((T,x),ω)) =ᵐ[P] (fun ω ↦ s.value ((T,x),ω)) :=
  ⟨ColoredCompetitorConstruction.constructed μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis,
    constructed_bounded μ p k r C hu γ hγ hγr hC u₀ β D basis hD h₀ hb,
    fun s' hs' T x ↦ unique μ p k r C hu γ hγ hγr hC u₀ β D basis s' _ hs'
      (constructed_bounded μ p k r C hu γ hγ hγr hC u₀ β D basis hD h₀ hb) T x⟩

end Colored
end BCCK.ColoredBoundedUniqueness
