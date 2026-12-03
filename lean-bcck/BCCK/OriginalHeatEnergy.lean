module
public import BCCK.OriginalHeatContraction
public import BCCK.SemigroupEnergyLimit
/-! # The GIVEN original heat family's actual complete energy space

The actual original family supplies its resolvent and generator-core completion.
Positive-time kernel action derives its contraction and symmetric pairings.
This named space preserves the actual shifted norm, injective original L²
inclusion and exact zero-time energy limit, with explicit complete Hilbert
instances for energy-core closure. It does not identify a separately given
regular Dirichlet form or impose a bounded original generator.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped Topology NNReal InnerProductSpace
noncomputable section
namespace BCCK.OriginalHeatEnergy
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
local notation "con" => OriginalHeatContraction.norm_apply_le μ p hp hn hmass hsym r C hu s
local notation "sym" => OriginalHeatContraction.inner_operator μ p hp hn hmass hsym r C hu s
local notation "R" => SymmetricSemigroupResolvent.operator s.operator s.continuous con
local notation "hi" => SymmetricSemigroupResolvent.injective_operator
  s.operator s.continuous con sym s.comp s.zero
local notation "rs" => SymmetricSemigroupResolvent.inner_operator s.operator s.continuous con sym
local notation "rn" => SemigroupClosedEnergy.coreSign s.operator s.continuous con sym s.comp s.zero
local notation "V" => ResolventEnergySpace.Space R hi rs rn
local instance : NormedAddCommGroup V := ResolventEnergySpace.instNormedAddCommGroupSpace R hi rs rn
local instance : InnerProductSpace ℝ V :=
  ResolventEnergySpace.instInnerProductSpaceRealSpace R hi rs rn

/-- The actual original heat generator-core energy completion. -/
def Space := Completion V
local notation "F" => Space μ p hp hn hmass hsym r C hu s
instance : NormedAddCommGroup F := inferInstanceAs (NormedAddCommGroup (Completion V))
instance : InnerProductSpace ℝ F := inferInstanceAs (InnerProductSpace ℝ (Completion V))
instance : CompleteSpace F := inferInstanceAs (CompleteSpace (Completion V))

/-- The genuine original spatial L² inclusion. -/
def inclusion : F →L[ℝ] Lp ℝ 2 μ := ResolventEnergySpace.completedInclusion R hi rs rn
local notation "j" => inclusion μ p hp hn hmass hsym r C hu s

/-- The actual original unshifted energy. -/
def energy (u v : F) : ℝ := ResolventEnergySpace.completedEnergy R hi rs rn u v
local notation "E" => energy μ p hp hn hmass hsym r C hu s

/-- The actual complete norm equals original L² norm squared plus energy. -/
theorem norm_sq (u : F) : ‖u‖^2 = ‖j u‖^2 + E u u :=
  SemigroupClosedEnergy.norm_sq s.operator s.continuous con sym s.comp s.zero u

/-- No hidden energy vector maps to zero in original L². -/
theorem injective_inclusion : Function.Injective j :=
  ResolventEnergySpace.injective_completedInclusion R hi rs rn

/-- The actual original finite-time energies have this exact zero-time limit. -/
theorem tendsto_finiteEnergy (u : F) :
    Filter.Tendsto (fun t : ℝ ↦ SemigroupEnergyEstimates.finiteEnergy s.operator t (j u))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (E u u)) :=
  SemigroupEnergyLimit.tendsto_finiteEnergy s.operator s.continuous con sym s.comp s.zero u
end BCCK.OriginalHeatEnergy
