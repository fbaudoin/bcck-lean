module
public import BCCK.IsometricRandomization
public import BCCK.ColoredHeatSpatialPrior
/-!
# Actual randomized original colored prior rows

The actual original product image of every chronological source row is its
weighted Bochner integral of the literal source chaos coefficients, on the same
Ω/P. The all-order source Kn row identity supplies the deterministic premise.
-/
@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredRandomizedPriorAux
variable {X H Ω : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (J : H →ₗᵢ[ℝ] Lp ℝ 2 μ) [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- Actual product sections preserve a proved spatial Bochner row integral
under the original ordered Wiener isometry. -/
theorem sections_integral (n : ℕ) (R : GivenChronologicalRows.Value D basis n)
    (F : X → GivenChronologicalCreation.Kernel D basis n) (c : X → X → ℝ)
    (h : ∀ᵐ z ∂μ, IsometricSpatialPriorRows.sections μ J R z = ∫ y, c z y • F y ∂μ) :
    ∀ᵐ z ∂μ,
      (fun ω ↦ IsometricRandomization.Original.product μ J D basis n R (z,ω)) =ᵐ[P]
      (fun ω ↦ (∫ y, c z y • GivenChronologicalCreation.orderedIntegral D basis n (F y) ∂μ)
        ω) := by
  have hr := IsometricRandomization.Original.sections μ J D basis n R
  filter_upwards [h, hr] with z hz hr
  have hc := (GivenChronologicalCreation.orderedIntegral D basis n).integral_comp_comm
    (μ := μ) (fun y ↦ c z y • F y)
  have he := (congrArg (GivenChronologicalCreation.orderedIntegral D basis n) hz).trans hc.symm
  simp only [map_smul] at he
  exact hr.trans (Filter.Eventually.of_forall (fun ω ↦ congrArg
    (fun f : Lp ℝ 2 P ↦ f ω) he))
end BCCK.ColoredRandomizedPriorAux

namespace BCCK.ColoredRandomizedPrior

theorem realInner_eq :
    (RCLike.innerProductSpace : InnerProductSpace ℝ ℝ) = RCLike.toInnerProductSpaceReal := rfl

open scoped TensorProduct
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2 * γ < r) (hC : 0 ≤ C)
  (hD : 0 < 1 + 2 * γ - r)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable)))

local notation "J" => RieszSobolev.realization μ γ p k.measurable
local notation "Prior" => ColoredHeatPriorFamily.kernels μ p k r C hu γ hγ hγr hC hD
  u₀ h₀ hb β D basis


local notation "Kers" => ColoredSourceChaosSum.kernels μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β

set_option maxHeartbeats 800000 in
/-- The genuine original scalar product image of the actual source row.
Opaque local data preserve the already-normalized instance types during
coercion elaboration; the mapped row and the original operator are unchanged. -/
abbrev source_image (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) (s : ℝ) :
    Lp ℝ 2 (μ.prod P) := by
  have R := ColoredHeatSpatialPrior.rowAt μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis n T hT x s
  have image := IsometricRandomization.Original.product μ J D basis n
  simp (config := {instances := true}) only [realInner_eq] at image R
  set_option backward.isDefEq.respectTransparency true in
    set_option backward.isDefEq.respectTransparency.types true in
      with_reducible exact image R

set_option maxHeartbeats 800000 in
/-- Every original positive-time source row has its actual source-coefficient
spatial integral representation, including order zero and the outer β. -/
abbrev source_inside (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :=
  (ColoredHeatSpatialPrior.spatial_prior_inside μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis n T hT x).mono
    (q := fun s ↦ ∀ hsp : 0 < s, ∀ _ : s < T, ∀ᵐ z ∂μ,
      (fun ω ↦ source_image μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis
        n T hT x s (z,ω)) =ᵐ[P]
      (fun ω ↦ (∫ y, ColoredHeatPriorPotential.spatialWeight p γ β (T-s) x z y •
        HilbertWienerTransport.integral D basis n (Kers s hsp y n) ∂μ) ω))
    (fun s hs (hsp : 0 < s) (hst : s < T) ↦ by
      have hkn := hs hsp hst
      let R := ColoredHeatSpatialPrior.rowAt μ p k r C hu γ hγ hγr hC hD
        u₀ h₀ hb β D basis n T hT x s
      let actualPrior := fun y ↦ Prior s hsp y n
      let helper := ColoredRandomizedPriorAux.sections_integral μ J D basis n
      simp (config := {instances := true}) only [realInner_eq] at helper R actualPrior hkn ⊢
      have hRF := helper R actualPrior
      have hC := hRF (fun z y ↦ ColoredHeatPriorPotential.spatialWeight p γ β (T-s) x z y)
      simp (config := {instances := true}) only
        [ColoredHeatPriorFamily.kernels_integral, source_image, R, actualPrior,
          ColoredHeatSpatialPrior.rowAt, ColoredHeatSpatialPrior.actualRow,
          ColoredHeatSignedRows.actualRow, ColoredHeatSignedRows.sourceRowFunction,
          realInner_eq] at hC hkn ⊢
      set_option backward.isDefEq.respectTransparency true in
        set_option backward.isDefEq.respectTransparency.types true in
          with_reducible exact hC hkn)

end BCCK.ColoredRandomizedPrior
