module

public import BCCK.SharedIsonormalBrownian
public import BCCK.GasketSimulationMesh
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # A common given-noise realization for the finite gasket driver family -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section

namespace BCCK.GasketIsonormalDrivers

abbrev Vertex := ↥GasketSimulationMesh.active
abbrev Spatial := EuclideanSpace ℝ Vertex

/-- The coordinate of the actual finite Euclidean space indexed by a mesh vertex. -/
def direction : Vertex → Spatial := EuclideanSpace.basisFun Vertex ℝ

theorem orthonormal_direction : Orthonormal ℝ direction :=
  (EuclideanSpace.basisFun Vertex ℝ).orthonormal

/-- Choose one concrete countable isonormal realization for all vertices and times. -/
def temporalIndices : Set (TemporalNoise.Space Spatial) :=
  (TemporalNoise.exists_countable_noise (H := Spatial)).choose

instance temporalIndices_countable : Countable temporalIndices :=
  (TemporalNoise.exists_countable_noise (H := Spatial)).choose_spec.choose

def temporalBasis : HilbertBasis temporalIndices ℝ (TemporalNoise.Space Spatial) :=
  (TemporalNoise.exists_countable_noise (H := Spatial)).choose_spec.choose_spec.choose

abbrev Sample := IsonormalConstruction.Sample temporalIndices
abbrev law := IsonormalConstruction.law temporalIndices

/-- The data passed to the predictable integration API. -/
def noise : IsonormalData.Data Spatial Sample law :=
  SharedIsonormalBrownian.data temporalBasis

/-- A single realization supplies the drivers and the stochastic integral. -/
def driver (x : Vertex) : ℝ≥0 → Sample → ℝ :=
  ContinuousHilbertNoise.version temporalBasis (direction x)

theorem brownian (x : Vertex) : IsBrownianReal (driver x) law :=
  SharedIsonormalBrownian.brownian temporalBasis (direction x)
    (orthonormal_direction.norm_eq_one x)

theorem independent_drivers : iIndepFun (fun x ω t ↦ driver x t ω) law :=
  SharedIsonormalBrownian.independent temporalBasis direction orthonormal_direction

theorem adapted (x : Vertex) : Adapted noise.filtration (driver x) :=
  SharedIsonormalBrownian.adapted temporalBasis (direction x)

theorem increment_indexed_ae (x : Vertex) (a b : ℝ≥0) :
    (fun ω ↦ driver x b ω - driver x a ω) =ᵐ[law]
      (fun ω ↦ noise.indexedNoise.W b (direction x) ω -
        noise.indexedNoise.W a (direction x) ω) :=
  SharedIsonormalBrownian.increment_indexed_ae temporalBasis (direction x) a b

theorem increment_independent_past (x : Vertex) (a b : ℝ≥0) (hab : a ≤ b) :
    Indep (noise.filtration a)
      (MeasurableSpace.comap (fun ω ↦ driver x b ω - driver x a ω) inferInstance) law :=
  SharedIsonormalBrownian.increment_independent_past temporalBasis (direction x) a b hab

theorem starts_zero : ∀ᵐ ω ∂law, ∀ x : Vertex, driver x 0 ω = 0 :=
  ae_all_iff.mpr (fun x ↦ (brownian x).toIsPreBrownianReal.eval_zero_ae_eq_zero)

end BCCK.GasketIsonormalDrivers
