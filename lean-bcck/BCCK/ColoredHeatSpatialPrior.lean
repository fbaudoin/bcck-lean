module
public import BCCK.ColoredPotentialIntegrability
public import BCCK.ColoredHeatSignedRows
public import BCCK.IsometricSpatialPriorRows
public import BCCK.IsometricPriorIntegral
/-!
# Actual colored weighted spatial prior rows

The original signed scalar potential recursion and its derived outer integrability
identify the actual chronological row section as a Bochner integral of the
all-order prior kernels. The source coupling is retained in the last heat weight;
the scalar order zero is included. Randomized physical convolution is subsequent.
-/
@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
private theorem canonicalRealInner_eq :
    (RCLike.innerProductSpace : InnerProductSpace ℝ ℝ) = RCLike.toInnerProductSpaceReal := rfl

private theorem curry_left {A B C : Type*} (f : A × B → C) (a : A) :
    Function.curry f a = fun b ↦ f (a,b) := rfl

namespace BCCK.ColoredHeatSpatialPriorAux
universe u
variable {X H : Type u} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (J : H →ₗᵢ[ℝ] Lp ℝ 2 μ)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "K" => GivenChronologicalCreation.Kernel D basis
local notation "W" => WhiteHeatChainMeasure.tuple μ
local notation "L" => IsometricChronologicalRows.prior μ J D basis

omit [P.IsComplete] in
theorem sections_eq_integral (n : ℕ) (R : GivenChronologicalRows.Value D basis n)
    {F : X → K n} (c : X → X → ℝ) (f : X → X × (Fin n → ℝ × X) → ℝ)
    (hF : ∀ᵐ z ∂μ, Integrable (fun y ↦ c z y • F y) μ)
    (hf : ∀ᵐ z ∂μ, Measurable (f z))
    (hrep : ∀ᵐ z ∂μ, ∀ᵐ y ∂μ,
      (L n (c z y • F y) : (Fin n → ℝ × X) → ℝ) =ᵐ[W n] (fun b ↦ f z (y,b)))
    (hsec : ∀ᵐ z ∂μ, ∀ᵐ b ∂W n, Integrable (fun y ↦ f z (y,b)) μ)
    (hg : ∀ᵐ z ∂μ, (fun b ↦ IsometricChronologicalRows.value μ J D basis n R (z,b))
      =ᵐ[W n] (fun b ↦ ∫ y, f z (y,b) ∂μ)) :
    ∀ᵐ z ∂μ, IsometricSpatialPriorRows.sections μ J R z = ∫ y, c z y • F y ∂μ :=
  IsometricPriorIntegral.sections_eq_integral μ (W n) (L n) J R F c f hF hf hrep hsec hg

end BCCK.ColoredHeatSpatialPriorAux

namespace BCCK.ColoredHeatSpatialPriorScalar
open ColoredPotentialIntegrability
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (γ : ℝ) (u₀ : X → ℝ) (β : ℝ)
local notation "Pot" => ColoredHeatPriorPotential.potential μ p γ u₀ β

def f (n : ℕ) (s T : ℝ) (x z : X) (q : X × (Fin n → ℝ × X)) : ℝ :=
  ColoredHeatPriorPotential.spatialWeight p γ β (T-s) x z q.1 * Pot n s q.1 q.2

omit [SigmaFinite μ] in
theorem inside (n : ℕ) (s T : ℝ) (hs : 0 < s) (hst : s < T) (x z : X)
    (w : Fin n → ℝ × X) (y : X) :
    rowIntegrand μ p γ u₀ β n T x s z w y = f μ p γ u₀ β n s T x z (y,w) := by
  dsimp only [rowIntegrand, f, ColoredHeatPriorPotential.spatialWeight]
  simp only [AdditiveHeatConvolution.kernel, Set.mem_Ioo, ite_eq_left (And.intro hs hst)]
  ring

variable (k : SourceHeatKernelProperties.Properties μ p) (h₀ : Measurable u₀)
include k h₀ in
theorem measurable_f (n : ℕ) (s T : ℝ) (x z : X) : Measurable (f μ p γ u₀ β n s T x z) := by
  have hW : Measurable (ColoredHeatPriorPotential.spatialWeight p γ β (T-s) x z) :=
    ((RieszKernel.measurable γ p k.measurable).ennreal_toReal.comp
      (measurable_const.prodMk measurable_id)).mul
      (measurable_const.mul (k.measurable.comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
  have hP := (ColoredHeatPriorPotential.measurable_potential μ p k γ u₀ h₀ β n).comp
    (show Measurable (fun q : X × (Fin n → ℝ × X) ↦ ((s,q.1),q.2)) by fun_prop)
  exact (hW.comp measurable_fst).mul hP

end BCCK.ColoredHeatSpatialPriorScalar

namespace BCCK.ColoredHeatSpatialPrior
open scoped TensorProduct
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2 * γ < r) (hC : 0 ≤ C)
  (hD : 0 < 1 + 2 * γ - r)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)
local notation "H" => RieszSobolev.Sobolev μ γ p k.measurable
local notation "v₀" => HeatInitialProfile.value μ p u₀

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable)))

local notation "J" => RieszSobolev.realization μ γ p k.measurable
local notation "L" => IsometricChronologicalRows.prior μ J D basis
local notation "Prior" => ColoredHeatPriorFamily.kernels μ p k r C hu γ hγ hγr hC hD
  u₀ h₀ hb β D basis
local notation "Pot" => ColoredHeatPriorPotential.potential μ p γ u₀ β
local notation "W" => WhiteHeatChainMeasure.tuple μ

abbrev sections (n : ℕ) :=
  IsometricSpatialPriorRows.sections (K := GivenChronologicalCreation.Kernel D basis n) μ J

abbrev valueFunction (n : ℕ) := IsometricChronologicalRows.value μ J D basis n

abbrev valueSections (n : ℕ) := IsometricSpatialPriorRows.factor_sections μ J (W n) (L n)

abbrev recoverIntegral (n : ℕ) :=
  IsometricPriorIntegral.eq_integral_of_representatives μ (W n) (L n)

abbrev recoverWeightedIntegral (n : ℕ) :=
  IsometricPriorIntegral.eq_weighted_integral μ (W n) (L n)

abbrev sectionsIntegralFunction (n : ℕ) :=
  ColoredHeatSpatialPriorAux.sections_eq_integral μ J D basis n

abbrev weightedRepresentativeFunction (n : ℕ) :=
  IsometricPriorIntegral.smul_representative μ (W n) (L n)

abbrev weighted_prior_representation (n : ℕ) (s : ℝ) (hs : 0 < s) (w : X → ℝ) :=
  weightedRepresentativeFunction μ p k γ D basis n (fun y ↦ Prior s hs y n)
    (fun y q ↦ Pot n s y q) w
    (ae_of_all μ (fun y ↦ ColoredHeatPriorPotential.prior_physical μ p k r C hu
      γ hγ hγr hC hD u₀ h₀ hb β D basis n s hs y))

abbrev actualRow (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :=
  ColoredHeatSignedRows.actualRow μ p k.measurable k.nonneg k.mass k.symmetric k.chapman
    r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T hT x

abbrev rowAt (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) (s : ℝ) :=
  actualRow μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T hT x s.toNNReal

set_option maxHeartbeats 800000 in
/-- Actual source row equals the weighted prior integral for almost every original
positive time below T and almost every original spatial coordinate. -/
abbrev spatial_prior_inside (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :=
  let hrow := ColoredHeatSignedRows.row_sections μ p k.measurable k.nonneg k.mass
    k.symmetric k.chapman r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T hT x
  let hrec := ColoredPotentialIntegrability.row_recursion μ p γ u₀ β k h₀
    r C hu hγ hγr hC hD hb n T hT x
  let hint := ColoredPotentialIntegrability.row_integrable μ p γ u₀ β k h₀
    r C hu hγ hγr hC hD hb n T hT x
  (hrow.and (hrec.and hint)).mono
    (q := fun s ↦ ∀ hsp : 0 < s, ∀ _ : s < T, ∀ᵐ z ∂μ,
      sections μ p k γ D basis n
        (rowAt μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T hT x s) z =
      ∫ y, ColoredHeatPriorPotential.spatialWeight p γ β (T-s) x z y • Prior s hsp y n ∂μ)
    (fun s hs ↦
    fun (hsp : 0 < s) (hst : s < T) ↦ by
      obtain ⟨hrow, hrec, hint⟩ := hs
      have hF := ae_of_all μ (fun z ↦ ColoredHeatPriorPotential.integrable_weighted_prior
        μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n s hsp
          (T-s) (sub_pos.mpr hst) x z)
      have hf := ae_of_all μ (fun z ↦ ColoredHeatSpatialPriorScalar.measurable_f
        μ p γ u₀ β k h₀ n s T x z)
      have hrep := ae_of_all μ (fun z ↦ weighted_prior_representation
        μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n s hsp
          (ColoredHeatPriorPotential.spatialWeight p γ β (T-s) x z))
      have hsec : ∀ᵐ z ∂μ, ∀ᵐ w ∂W n,
          Integrable (fun y ↦ ColoredHeatSpatialPriorScalar.f μ p γ u₀ β n s T x z (y,w)) μ := by
        filter_upwards [hint] with z hz
        filter_upwards [hz] with w hw
        have he : ColoredPotentialIntegrability.rowIntegrand μ p γ u₀ β n T x s z w =
            (fun y ↦ ColoredHeatSpatialPriorScalar.f μ p γ u₀ β n s T x z (y,w)) := by
          funext y
          exact ColoredHeatSpatialPriorScalar.inside μ p γ u₀ β n s T hsp hst x z w y
        exact he ▸ hw
      have hsrow := Measure.ae_ae_eq_curry_of_prod hrow
      have hrcInside : ∀ᵐ z ∂μ,
          (fun w ↦ Pot (n+1) T x ((WhiteTemporalRows.lastSplit (X := X) n).symm (s,z,w)))
            =ᵐ[W n]
          (fun w ↦ ∫ y, ColoredHeatSpatialPriorScalar.f μ p γ u₀ β n s T x z (y,w) ∂μ) := by
        filter_upwards [hrec] with z hz
        filter_upwards [hz] with w hw
        have he : (∫ y, ColoredPotentialIntegrability.rowIntegrand
              μ p γ u₀ β n T x s z w y ∂μ) =
            ∫ y, ColoredHeatSpatialPriorScalar.f μ p γ u₀ β n s T x z (y,w) ∂μ := by
          apply integral_congr_ae
          exact ae_of_all μ (fun y ↦
            ColoredHeatSpatialPriorScalar.inside μ p γ u₀ β n s T hsp hst x z w y)
        exact hw.trans he
      have hg := (hsrow.and hrcInside).mono (fun _ h ↦ h.1.symm.trans h.2)
      let R := rowAt μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T hT x s
      let actualPrior := fun y ↦ Prior s hsp y n
      let helper := sectionsIntegralFunction μ p k γ D basis n
      simp (config := { instances := true }) only
        [curry_left, sections, rowAt, actualRow, ColoredHeatSignedRows.actualRow,
          ColoredHeatSignedRows.sourceRowFunction, canonicalRealInner_eq]
        at helper actualPrior hF hrep hg ⊢
      have hRF := helper R (F := actualPrior)
      have hC := hRF (fun z ↦ ColoredHeatPriorPotential.spatialWeight p γ β (T-s) x z)
      have hBody := hC (fun z ↦ ColoredHeatSpatialPriorScalar.f μ p γ u₀ β n s T x z)
      have hIF := hBody hF
      have hM := hIF hf
      have hRP := hM hrep
      have hSC := hRP hsec
      simp (config := { instances := true }) only
        [actualPrior, R, rowAt, actualRow, ColoredHeatSignedRows.actualRow,
          ColoredHeatSignedRows.sourceRowFunction] at hSC
      set_option backward.isDefEq.respectTransparency true in
        set_option backward.isDefEq.respectTransparency.types true in
          with_reducible exact hSC hg)

end BCCK.ColoredHeatSpatialPrior
