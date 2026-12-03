module
public import BCCK.SemigroupGeneratorGraph
public import BCCK.ResolventEnergySpace
public import BCCK.SemigroupClosedEnergy
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # An honestly associated closed form equals actual heat energy

A complete shifted-form Hilbert space `V` is given with its genuine bounded
inclusion `j` into the ambient Hilbert space. `WeakGraph` expresses the weak
associated-generator equation for the form `⟪u,v⟫ - ⟪j u,j v⟫`. If this entire
weak graph agrees with the actual C0 semigroup's right generator, its actual
Laplace resolvent factors as `j j*`. Injectivity of `j` then derives density of
its adjoint range, not an assumed operator-core density theorem. Consequently
the actual resolvent energy completion is isometric onto the given form space,
with the same ambient vectors and exactly the same unshifted energy.

No regularity, capacity, boundary-core or canonical killed-part assertion is
made here. A source application must still provide the honest weak association
for its original given form, rather than a supplied resolvent factorization.
-/
@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped Topology NNReal InnerProductSpace
noncomputable section
namespace BCCK.ClosedFormAssociation
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (j : V →L[ℝ] H)

/-- The unshifted form determined by the given shifted-form Hilbert norm. -/
def energy (u v : V) : ℝ := inner ℝ u v-inner ℝ (j u) (j v)

/-- The full weak associated-generator equation, with the nonpositive generator sign. -/
def WeakGraph (f a : H) : Prop :=
  ∃ v : V, j v = f ∧ ∀ w : V, energy j v w = -inner ℝ a (j w)

/-- Riesz representation gives the literal inverse inclusion-adjoint graph equation. -/
theorem weakGraph_iff (f a : H) :
    WeakGraph j f a ↔ j (j.adjoint (f-a)) = f := by
  constructor
  · rintro ⟨v,hv,he⟩
    have heq : v = j.adjoint (f-a) := by
      apply ext_inner_right ℝ
      intro w
      have hw := he w
      rw [energy,hv] at hw
      rw [ContinuousLinearMap.adjoint_inner_left,inner_sub_left]
      linarith
    rw [← heq,hv]
  · intro he
    refine ⟨j.adjoint (f-a),he,fun w ↦ ?_⟩
    rw [energy,he,ContinuousLinearMap.adjoint_inner_left,inner_sub_left]
    ring

omit [CompleteSpace V] [CompleteSpace H] in
/-- A contractive genuine inclusion makes the unshifted form nonnegative. -/
theorem energy_nonneg (hj : ∀ v, ‖j v‖ ≤ ‖v‖) (v : V) : 0 ≤ energy j v v := by
  rw [energy,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  exact sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hj v))

/-- Injectivity of the actual inclusion derives density of its adjoint range. -/
theorem denseRange_adjoint (hj : Function.Injective j) : DenseRange j.adjoint := by
  have hk : j.ker = ⊥ := LinearMap.ker_eq_bot.mpr hj
  have he := j.orthogonal_ker
  rw [hk,Submodule.bot_orthogonal_eq_top] at he
  change Dense (j.adjoint.range : Set V)
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr he.symm

variable (T : ℝ≥0 → H →L[ℝ] H)
  (hc : ∀ f, Continuous (fun t : ℝ≥0 ↦ T t f))
  (hcon : ∀ t f, ‖T t f‖ ≤ ‖f‖)
  (hadd : ∀ t s, (T t).comp (T s) = T (t+s))
  (hzero : T 0 = ContinuousLinearMap.id ℝ H)
  (hassoc : ∀ f a : H, SemigroupGeneratorGraph.HasRightDerivative T f a ↔ WeakGraph j f a)

include hadd hzero hassoc in
/-- The actual vectorwise Laplace resolvent factors through the given form inclusion. -/
theorem laplace_factorization :
    SymmetricSemigroupResolvent.operator T hc hcon = j.comp j.adjoint := by
  ext f
  have hw : WeakGraph j (j (j.adjoint f)) (j (j.adjoint f)-f) := by
    rw [weakGraph_iff]
    simp only [sub_sub_cancel]
  have hd := (hassoc _ _).mpr hw
  have hr := (SemigroupGeneratorGraph.rightDerivative_iff_resolvent T hc hcon hadd hzero _ _).mp hd
  simpa only [sub_sub_cancel,ContinuousLinearMap.comp_apply] using hr

variable (hsym : ∀ t f g, inner ℝ (T t f) g = inner ℝ f (T t g))
  (hj : Function.Injective j)
local notation "R" => SymmetricSemigroupResolvent.operator T hc hcon
local notation "ri" => SymmetricSemigroupResolvent.injective_operator T hc hcon hsym hadd hzero
local notation "rs" => SymmetricSemigroupResolvent.inner_operator T hc hcon hsym
local notation "rn" => SemigroupClosedEnergy.coreSign T hc hcon hsym hadd hzero
local notation "K" => ResolventEnergySpace.Space R ri rs rn
local instance : NormedAddCommGroup K := ResolventEnergySpace.instNormedAddCommGroupSpace R ri rs rn
local instance : InnerProductSpace ℝ K := ResolventEnergySpace.instInnerProductSpaceRealSpace R ri rs rn
local notation "toD" => ResolventEnergySpace.toDomain R ri rs rn
local notation "pre" => SymmetricResolventOperator.preimage R ri

/-- The actual generator-core vector represented in the original form space. -/
def coreMap : K →ₗ[ℝ] V where
  toFun u := j.adjoint (pre (toD u))
  map_add' u v := by
    change j.adjoint (pre (toD u+toD v)) = _
    rw [map_add,map_add]
  map_smul' a u := by
    change j.adjoint (pre (a • toD u)) = _
    rw [map_smul,map_smul]
    rfl

include hassoc in
/-- Core representation preserves the genuine ambient vector. -/
theorem coreMap_ambient (u : K) :
    j (coreMap j T hc hcon hadd hzero hsym u) = (toD u : H) := by
  change j (j.adjoint (pre (toD u))) = _
  rw [← ContinuousLinearMap.comp_apply,
    ← laplace_factorization j T hc hcon hadd hzero hassoc]
  exact SymmetricResolventOperator.resolvent_preimage R ri (toD u)

include hassoc in
/-- The original shifted form equals the actual inverse-range shifted form on the core. -/
theorem coreMap_inner (u v : K) :
    inner ℝ (coreMap j T hc hcon hadd hzero hsym u)
      (coreMap j T hc hcon hadd hzero hsym v) = inner ℝ u v := by
  change inner ℝ (j.adjoint (pre (toD u))) (coreMap j T hc hcon hadd hzero hsym v) = _
  rw [ContinuousLinearMap.adjoint_inner_left,
    coreMap_ambient j T hc hcon hadd hzero hassoc hsym]
  change _ = ResolventForm.shifted R ri (toD u) (toD v)
  rw [ResolventForm.shifted_eq]

/-- The actual core identification is a real linear isometry. -/
def coreIsometry : K →ₗᵢ[ℝ] V where
  __ := coreMap j T hc hcon hadd hzero hsym
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [real_inner_self_eq_norm_sq] using
      coreMap_inner j T hc hcon hadd hzero hassoc hsym u u

include hj hassoc in
/-- The associated operator core is dense in the given form norm, derived from injectivity. -/
theorem denseRange_coreIsometry : DenseRange (coreIsometry j T hc hcon hadd hzero hassoc hsym) := by
  apply (denseRange_adjoint j hj).mono
  rintro _ ⟨f,rfl⟩
  let u : K := (⟨R f,⟨f,rfl⟩⟩ : SymmetricResolventOperator.domain R)
  refine ⟨u,?_⟩
  change j.adjoint (pre (toD u)) = j.adjoint f
  rw [show pre (toD u) = f from SymmetricResolventOperator.preimage_resolvent R ri f]

/-- The actual energy completion maps isometrically into the original form space. -/
def completedIsometry : Completion K →ₗᵢ[ℝ] V :=
  (coreIsometry j T hc hcon hadd hzero hassoc hsym).fromCompletion

include hj in
/-- This completion identification is onto the entire given form space. -/
theorem surjective_completedIsometry :
    Function.Surjective (completedIsometry j T hc hcon hadd hzero hassoc hsym) := by
  let L := completedIsometry j T hc hcon hadd hzero hassoc hsym
  have hclosed : IsClosed (Set.range L) :=
    L.isometry.antilipschitzWith.isClosed_range L.isometry.uniformContinuous
  have hd : DenseRange L := by
    apply (denseRange_coreIsometry j T hc hcon hadd hzero hassoc hsym hj).mono
    rintro _ ⟨u,rfl⟩
    exact ⟨(u : Completion K),LinearIsometry.fromCompletion_apply_coe _ u⟩
  exact Set.range_eq_univ.mp (hclosed.closure_eq.symm.trans hd.closure_eq)
/-- The complete identification retains exactly the actual ambient inclusion. -/
theorem completed_ambient (u : Completion K) :
    j (completedIsometry j T hc hcon hadd hzero hassoc hsym u) =
      ResolventEnergySpace.completedInclusion R ri rs rn u := by
  refine Completion.induction_on u (isClosed_eq
    (j.continuous.comp (completedIsometry j T hc hcon hadd hzero hassoc hsym).continuous)
    (ResolventEnergySpace.completedInclusion R ri rs rn).continuous) ?_
  intro v
  rw [completedIsometry,LinearIsometry.fromCompletion_apply_coe,
    ResolventEnergySpace.completedInclusion_coe]
  exact coreMap_ambient j T hc hcon hadd hzero hassoc hsym v

/-- The complete identification retains exactly the actual unshifted bilinear energy. -/
theorem completed_energy (u v : Completion K) :
    energy j (completedIsometry j T hc hcon hadd hzero hassoc hsym u)
      (completedIsometry j T hc hcon hadd hzero hassoc hsym v) =
      ResolventEnergySpace.completedEnergy R ri rs rn u v := by
  rw [energy,completed_ambient,completed_ambient]
  rw [(completedIsometry j T hc hcon hadd hzero hassoc hsym).inner_map_map]
  rfl

end BCCK.ClosedFormAssociation
