module
public import BCCK.SemigroupEnergyEstimates
public import BCCK.ResolventEnergySpace
public import BCCK.HilbertImageBall
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Actual complete-energy domain and exact finite-time supremum

The genuine generator-core estimates extend by energy density. Actual bounded
energy time averages and closed image balls derive the converse membership
and sharp bound. Injectivity identifies the exact energy supremum. A proved
finite-time comparison therefore yields true complete-energy contraction.
No characterization, truncation stability or spectral model is assumed.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped Topology NNReal InnerProductSpace
noncomputable section
namespace BCCK.SemigroupClosedEnergy
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (T : ℝ≥0 → H →L[ℝ] H)
  (hc : ∀ f, Continuous (fun t : ℝ≥0 ↦ T t f))
  (hcon : ∀ t f, ‖T t f‖ ≤ ‖f‖)
  (hsym : ∀ t f g, inner ℝ (T t f) g = inner ℝ f (T t g))
  (hadd : ∀ t s, (T t).comp (T s) = T (t+s))
  (hzero : T 0 = ContinuousLinearMap.id ℝ H)
local notation "R" => SymmetricSemigroupResolvent.operator T hc hcon
local notation "inj" => SymmetricSemigroupResolvent.injective_operator T hc hcon hsym hadd hzero
local notation "rsym" => SymmetricSemigroupResolvent.inner_operator T hc hcon hsym
local notation "D" => SymmetricResolventOperator.domain R
local notation "A" => SymmetricResolventOperator.operator R inj

theorem coreSign (u : D) : inner ℝ (u : H) (A u) ≤ 0 :=
  SemigroupGeneratorGraph.inner_nonpos_of_rightDerivative T hcon hzero
    (SemigroupCoreContraction.hasRightDerivative_core T hc hcon hsym hadd hzero u)

local notation "sign" => coreSign T hc hcon hsym hadd hzero
local notation "V" => ResolventEnergySpace.Space R inj rsym sign
local instance : NormedAddCommGroup V :=
  ResolventEnergySpace.instNormedAddCommGroupSpace R inj rsym sign
local instance : InnerProductSpace ℝ V :=
  ResolventEnergySpace.instInnerProductSpaceRealSpace R inj rsym sign

abbrev Space := Completion V
local notation "W" => Space T hc hcon hsym hadd hzero

def inclusion : W →L[ℝ] H := ResolventEnergySpace.completedInclusion R inj rsym sign
local notation "j" => inclusion T hc hcon hsym hadd hzero

def energy (u v : W) : ℝ := ResolventEnergySpace.completedEnergy R inj rsym sign u v
local notation "E" => energy T hc hcon hsym hadd hzero
local notation "Et" => SemigroupEnergyEstimates.finiteEnergy T

theorem norm_sq (u : W) : ‖u‖^2 = ‖j u‖^2 + E u u := by
  have he := ResolventEnergySpace.shifted_completedEnergy R inj rsym sign u u
  simpa only [energy,inclusion,real_inner_self_eq_norm_sq] using he.symm

theorem energy_nonneg (u : W) : 0 ≤ E u u :=
  ResolventEnergySpace.completedEnergy_nonneg R inj rsym sign u

theorem finiteEnergy_le (t : ℝ) (ht : 0 < t) (u : W) : Et t (j u) ≤ E u u := by
  refine Completion.induction_on u (isClosed_le ?_ ?_) ?_
  · dsimp only [SemigroupEnergyEstimates.finiteEnergy]
    fun_prop
  · dsimp only [energy,ResolventEnergySpace.completedEnergy]
    fun_prop
  · intro v
    rw [show j (v : W) = (ResolventEnergySpace.toDomain R inj rsym sign v : H) from
      ResolventEnergySpace.completedInclusion_coe R inj rsym sign v]
    change Et t _ ≤ ResolventEnergySpace.completedEnergy R inj rsym sign (v : W) (v : W)
    rw [ResolventEnergySpace.completedEnergy_coe]
    exact SemigroupEnergyEstimates.core_finiteEnergy_le T hc hcon hsym hadd hzero t ht _

def averageVector (t : ℝ) (ht : 0 < t) (f : H) : V :=
  SemigroupAveragedEnergy.averagedCore T hc hcon hadd hzero t ht.le f

theorem inclusion_average (t : ℝ) (ht : 0 < t) (f : H) :
    j (averageVector T hc hcon hsym hadd hzero t ht f : W) = SemigroupTimeAverage.average T t f :=
  ResolventEnergySpace.completedInclusion_coe R inj rsym sign _

theorem average_energy_le (t : ℝ) (ht : 0 < t) (f : H) :
    E (averageVector T hc hcon hsym hadd hzero t ht f : W)
      (averageVector T hc hcon hsym hadd hzero t ht f : W) ≤ Et t f := by
  change ResolventEnergySpace.completedEnergy R inj rsym sign _ _ ≤ _
  rw [ResolventEnergySpace.completedEnergy_coe]
  exact SemigroupEnergyEstimates.average_energy_le T hc hcon hsym hadd hzero t ht f

/-- A genuine finite-time energy bound produces an actual complete-energy preimage. -/
theorem exists_of_finiteEnergy_bound (f : H) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ t : ℝ, 0 < t → Et t f ≤ M) : ∃ u : W, j u = f ∧ E u u ≤ M := by
  let τ : ℕ → ℝ := fun n ↦ ((n : ℝ)+1)⁻¹
  have hτ (n : ℕ) : 0 < τ n := by dsimp only [τ]; positivity
  let u : ℕ → W := fun n ↦ (averageVector T hc hcon hsym hadd hzero (τ n) (hτ n) f : W)
  let B : ℝ := Real.sqrt (‖f‖^2+M)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hu (n : ℕ) : ‖u n‖ ≤ B := by
    apply (sq_le_sq₀ (norm_nonneg _) hB).mp
    rw [show B^2 = ‖f‖^2+M from Real.sq_sqrt (by positivity),norm_sq]
    have he := (average_energy_le T hc hcon hsym hadd hzero (τ n) (hτ n) f).trans (hb _ (hτ n))
    have hn := SemigroupTimeAverage.norm_average_le T hcon (τ n) (hτ n) f
    have hn' := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hn
    change ‖j (u n)‖^2 + E (u n) (u n) ≤ _
    rw [inclusion_average]
    exact add_le_add hn' he
  have ht : Tendsto τ atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall hτ⟩
    simpa only [τ,one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hl : Tendsto (fun n ↦ j (u n)) atTop (𝓝 f) := by
    have he := (SemigroupTimeAverage.tendsto_average T hc hzero f).comp ht
    simpa only [u,inclusion_average,Function.comp_def] using he
  obtain ⟨v,hv,hvn⟩ := HilbertImageBall.exists_image_of_tendsto j
    (ResolventEnergySpace.denseRange_completedInclusion R inj rsym sign) B hB u hu hl
  refine ⟨v,hv,?_⟩
  have he := (sq_le_sq₀ (norm_nonneg _) hB).mpr hvn
  rw [show B^2 = ‖f‖^2+M from Real.sq_sqrt (by positivity),norm_sq,hv] at he
  linarith

include hcon in
omit [CompleteSpace H] in
theorem finiteEnergy_nonneg (t : ℝ) (ht : 0 < t) (f : H) : 0 ≤ Et t f := by
  apply div_nonneg _ ht.le
  have he := SemigroupDifferenceForm.nonneg T hcon t.toNNReal f
  change 0 ≤ inner ℝ f (f-T t.toNNReal f) at he
  simpa only [inner_sub_right,SourceSemigroupKernelSymmetry.extend] using he

theorem energy_le_of_bound (u : W) (M : ℝ)
    (hb : ∀ t : ℝ, 0 < t → Et t (j u) ≤ M) : E u u ≤ M := by
  have hM : 0 ≤ M := (finiteEnergy_nonneg T hcon 1 zero_lt_one (j u)).trans (hb 1 zero_lt_one)
  obtain ⟨v,hv,he⟩ := exists_of_finiteEnergy_bound T hc hcon hsym hadd hzero (j u) M hM hb
  have hvu : v = u := ResolventEnergySpace.injective_completedInclusion R inj rsym sign hv
  simpa only [hvu] using he

theorem energy_isLUB (u : W) :
    IsLUB (Set.range (fun t : {t : ℝ // 0 < t} ↦ Et t (j u))) (E u u) := by
  constructor
  · rintro y ⟨t,rfl⟩
    exact finiteEnergy_le T hc hcon hsym hadd hzero t t.property u
  · intro M hM
    exact energy_le_of_bound T hc hcon hsym hadd hzero u M
      (fun t ht ↦ hM ⟨⟨t,ht⟩,rfl⟩)

theorem energy_eq_sup (u : W) :
    E u u = sSup (Set.range (fun t : {t : ℝ // 0 < t} ↦ Et t (j u))) := by
  exact ((energy_isLUB T hc hcon hsym hadd hzero u).csSup_eq
    ⟨Et 1 (j u),⟨⟨1,zero_lt_one⟩,rfl⟩⟩).symm

/-- Literal complete-energy domain is EXACTLY finite bounded positive-time energies. -/
theorem mem_range_iff_bounded (f : H) :
    f ∈ Set.range j ↔ ∃ M : ℝ, ∀ t : ℝ, 0 < t → Et t f ≤ M := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨E u u,fun t ht ↦ finiteEnergy_le T hc hcon hsym hadd hzero t ht u⟩
  · rintro ⟨M,hb⟩
    have hM : 0 ≤ M := (finiteEnergy_nonneg T hcon 1 zero_lt_one f).trans (hb 1 zero_lt_one)
    obtain ⟨u,hu,_⟩ := exists_of_finiteEnergy_bound T hc hcon hsym hadd hzero f M hM hb
    exact ⟨u,hu⟩

/-- A proved finite-time comparison yields genuine complete-energy membership and contraction. -/
theorem transfer_contraction (u : W) (g : H)
    (hg : ∀ t : ℝ, 0 < t → Et t g ≤ Et t (j u)) :
    ∃ v : W, j v = g ∧ E v v ≤ E u u :=
  exists_of_finiteEnergy_bound T hc hcon hsym hadd hzero g (E u u)
    (energy_nonneg T hc hcon hsym hadd hzero u)
    (fun t ht ↦ (hg t ht).trans (finiteEnergy_le T hc hcon hsym hadd hzero t ht u))
end BCCK.SemigroupClosedEnergy
