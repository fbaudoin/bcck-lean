module

public import BCCK.SourceClosedFormAssociation
public import BCCK.OriginalFormPartIdeal
public import BCCK.PositiveFormEnergy

/-! # The literal original positive-part test and its energy sign -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace BCCK.SourceFormPositivePart

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (j : V →L[ℝ] Lp ℝ 2 μ) (hDir : SourceDirichletFormContract.Dirichlet μ j)
  (hAssoc : ∀ f a : Lp ℝ 2 μ, (f,a) ∈ s.generator.graph ↔
    ClosedFormAssociation.WeakGraph j f a)

local notation "L" => SourceClosedFormAssociation.identification μ p hp hn hmass hsym r C hu s j hAssoc
local notation "onto" => SourceClosedFormAssociation.surjective_identification
  μ p hp hn hmass hsym r C hu s j hDir.injective hAssoc
local notation "inclusion" => OriginalHeatEnergy.inclusion μ p hp hn hmass hsym r C hu s
local notation "same" => SourceClosedFormAssociation.identification_ambient
  μ p hp hn hmass hsym r C hu s j hAssoc
local notation "mn" => OriginalFormLattice.minimum μ p hp hn hmass hsym r C hu s
local notation "mx" => OriginalFormLattice.maximum μ p hp hn hmass hsym r C hu s

include hp hn hmass hsym hu hAssoc hDir in
/-- The positive part lies in the unchanged original form and its original
energy pairs nonnegatively with the untruncated test vector. -/
theorem exists_test (v : V) :
    ∃ w : V, j w = Lp.posPart (j v) ∧ 0 ≤ ClosedFormAssociation.energy j v w := by
  obtain ⟨u,rfl⟩ := onto v
  let w := mx u 0
  have hrep : (j (L w) : X → ℝ) =ᵐ[μ] fun x ↦ max (j (L u) x) 0 := by
    rw [same,same]
    filter_upwards [OriginalFormLattice.maximum_ae μ p hp hn hmass hsym r C hu s u 0,
      Lp.coeFn_zero ℝ 2 μ] with x hx hz
    simpa only [w,map_zero,hz,Pi.zero_apply] using hx
  refine ⟨L w,Lp.ext (hrep.trans (Lp.coeFn_posPart (j (L u))).symm),?_⟩
  apply (hDir.nonnegative (L w)).trans (PositiveFormEnergy.energy_le μ j (L u) (L w) hrep ?_)
  rw [← map_sub,(L).norm_map,(L).norm_map,(L).norm_map]
  have hlt := OriginalFormLattice.norm_sq_sum_le μ p hp hn hmass hsym r C hu s u 0
  have hsplit : mn u 0 + w = u := by
    dsimp only [w]
    rw [OriginalFormLattice.minimum,OriginalFormLattice.maximum,← smul_add]
    module
  have hminus : u-w = mn u 0 := sub_eq_of_eq_add hsplit.symm
  rw [hminus,add_comm]
  simpa only [norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,w] using hlt

end BCCK.SourceFormPositivePart
