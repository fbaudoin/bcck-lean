module

public import BCCK.GasketDriverItoAtoms
public import BCCK.GivenItoVolterraAtom

/-! # The continuous stochastic update integrates the original gasket drivers -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 4096

namespace BCCK.GasketSdeOriginalDriverIntegral

attribute [local irreducible] PAM.GasketFiniteCells.vertices PAM.GasketFiniteCells.cells

open GasketIsonormalDrivers

local notation "ν" => PAM.HilbertStepEnergy.timeMeasure.prod law
local notation "N" => noise.indexedNoise
local notation "G" => HilbertNoisePresentation.unitMass (H := Spatial)
local notation "E" => GivenChronologicalCreation.predictableEquivalence noise temporalBasis
local notation "S" => HilbertNoisePresentation.equivalence temporalBasis
local notation "R" => PAM.ElementaryPredictableLp.rawMap G N

def atomClass (i : Vertex) (a b : ℝ≥0) (hab : a ≤ b) (ξ : Sample → ℝ)
    (hξ : Measurable[noise.filtration a] ξ) (hξ₂ : MemLp ξ 2 law) :
    GivenChronologicalCreation.Target noise :=
  E (R (Finsupp.single (GasketDriverItoAtoms.atom i a b hab ξ hξ hξ₂) 1))

/-- The elementary test has exactly its scalar coefficient along the actual driver direction. -/
theorem atomClass_ae (i : Vertex) (a b : ℝ≥0) (hab : a ≤ b) (ξ : Sample → ℝ)
    (hξ : Measurable[noise.filtration a] ξ) (hξ₂ : MemLp ξ 2 law) :
    (atomClass i a b hab ξ hξ hξ₂).val =ᵐ[ν]
      (fun q ↦ PAM.PredictableStep.step a b ξ q.1 q.2 • direction i) := by
  let A := GasketDriverItoAtoms.atom i a b hab ξ hξ hξ₂
  have he : S (PAM.ElementarySpatialField.atomVector G N A) = direction i := by
    rw [PAM.ElementarySpatialField.atomVector, HilbertNoisePresentation.mass_eq_one, inv_one, one_smul]
    change HilbertNoisePresentation.realization temporalBasis (PAM.SpatialCovarianceHilbert.embed _
      (PAM.SpatialCovarianceHilbert.single _ (direction i) 1)) = direction i
    rw [HilbertNoisePresentation.realization_embed]
    change (Finsupp.single (direction i) (1:ℝ)).sum (fun v a ↦ a • v) = direction i
    simp
  filter_upwards [GivenChronologicalCreation.predictableEquivalence_ae noise temporalBasis
    (R (Finsupp.single A 1)), GivenItoVolterraAtom.atom_field_ae noise A] with q h₁ h₂
  change (E (R (Finsupp.single A 1))).val q = _
  change (E (R (Finsupp.single A 1))).val q = S ((R (Finsupp.single A 1)).val q) at h₁
  rw [h₁, h₂]
  change S (PAM.PredictableStep.step a b ξ q.1 q.2 • PAM.ElementarySpatialField.atomVector G N A) = _
  exact (map_smul (S) _ _).trans (congrArg (_ • ·) he)

/-- The same stochastic process used by the SDE returns the given Brownian
increment times every original adapted square-integrable scalar atom coefficient. -/
theorem terminal_ae (i : Vertex) (a b : ℝ≥0) (hab : a ≤ b) (ξ : Sample → ℝ)
    (hξ : Measurable[noise.filtration a] ξ) (hξ₂ : MemLp ξ 2 law) (t : ℝ≥0) (ht : b ≤ t) :
    GivenItoVolterra.process noise temporalBasis (atomClass i a b hab ξ hξ hξ₂) t =ᵐ[law]
      (fun ω ↦ ξ ω * (driver i b ω - driver i a ω)) :=
  (GivenItoVolterraAtom.terminal noise temporalBasis
    (GasketDriverItoAtoms.atom i a b hab ξ hξ hξ₂) t ht).trans
      (GasketDriverItoAtoms.atom_integral_ae i a b hab ξ hξ hξ₂)

end BCCK.GasketSdeOriginalDriverIntegral
