module
public import BCCK.ClosedHalfLineHeatIntertwining
public import BCCK.ClosedHalfLineClosedForm
public import BCCK.ClosedHalfLineEvenRange
public import BCCK.EuclideanGaussianSchwartzForm

/-! # The reflected closed form is the even part of the Gaussian closed form -/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal InnerProductSpace Topology
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ClosedHalfLineEvenEnergy

open NestedIntervalReflectedLaw NestedIntervalReflectedDensity
open ClosedHalfLineHeatKernel ClosedHalfLineClosedForm
open ClosedHalfLineEvenExtension ClosedHalfLineHeatIntertwining
local notation "μ" => ClosedHalfLineLebesgue.measure
local notation "ν" => (volume : Measure Line)
local notation "p" => EuclideanGaussianSource.sourceKernel 1
local notation "q" => imageKernel
local notation "S" => EuclideanGaussianSemigroup.semigroup 1
local notation "P" => (EuclideanGaussianSemigroup.semigroup 1).operator
local notation "Q" => semigroup.operator
local notation "j" => ClosedHalfLineClosedForm.inclusion
local notation "J" => EuclideanGaussianClosedForm.inclusion 1
local notation "E" => EuclideanGaussianClosedForm.energy 1
local notation "C" => ClosedHalfLineHeatKernel.upperConstant
local notation "D" => EuclideanGaussianSemigroup.upperConstant 1
local notation "hc" => continuousOn_kernel
local notation "hd" => EuclideanGaussianClosedForm.continuousOn_sourceKernel 1
local notation "k" => EuclideanGaussianSource.properties 1
local notation "hn" => properties.nonneg
local notation "hm" => properties.mass
local notation "hs" => (fun t (_ : 0 < t) x y ↦ properties.symmetric t x y)
local notation "kn" => (EuclideanGaussianSource.properties 1).nonneg
local notation "km" => (EuclideanGaussianSource.properties 1).mass
local notation "ks" => (fun t (_ : 0 < t) x y ↦ (EuclideanGaussianSource.properties 1).symmetric t x y)
local notation "ku" => EuclideanGaussianSemigroup.uniform_upper 1
local notation "con" => OriginalHeatContraction.norm_apply_le μ q hc hn hm hs (1/2) C upper semigroup
local notation "sym" => OriginalHeatContraction.inner_operator μ q hc hn hm hs (1/2) C upper semigroup
local notation "conL" => OriginalHeatContraction.norm_apply_le ν p hd kn km ks ((1:ℕ)/2) D ku S
local notation "symL" => OriginalHeatContraction.inner_operator ν p hd kn km ks ((1:ℕ)/2) D ku S

theorem finiteEnergy_eq (t : ℝ) (f : HalfL2) :
    SemigroupEnergyEstimates.finiteEnergy Q t f =
      SemigroupEnergyEstimates.finiteEnergy P t (isometry f) := by
  simp only [SemigroupEnergyEstimates.finiteEnergy,SourceSemigroupKernelSymmetry.extend,
    ← isometry_intertwines,inner_isometry]

theorem mem_range (f : HalfL2) : f ∈ Set.range j ↔ isometry f ∈ Set.range J := by
  have h₁ : f ∈ Set.range j ↔ ∃ M : ℝ, ∀ t > 0, SemigroupEnergyEstimates.finiteEnergy Q t f ≤ M :=
    SemigroupClosedEnergy.mem_range_iff_bounded Q semigroup.continuous con sym semigroup.comp
      semigroup.zero f
  have h₂ : isometry f ∈ Set.range J ↔ ∃ M : ℝ, ∀ t > 0,
      SemigroupEnergyEstimates.finiteEnergy P t (isometry f) ≤ M :=
    SemigroupClosedEnergy.mem_range_iff_bounded P (EuclideanGaussianSemigroup.semigroup 1).continuous
      conL symL (EuclideanGaussianSemigroup.semigroup 1).comp
      (EuclideanGaussianSemigroup.semigroup 1).zero (isometry f)
  rw [h₁,h₂]
  simp only [finiteEnergy_eq]

/-- Even extension in the true shifted energy space. -/
def extendEnergy (u : SpaceOfForm) : EuclideanGaussianClosedForm.SpaceOfForm 1 :=
  ((mem_range (j u)).mp ⟨u,rfl⟩).choose

theorem inclusion_extend (u : SpaceOfForm) : J (extendEnergy u) = isometry (j u) :=
  ((mem_range (j u)).mp ⟨u,rfl⟩).choose_spec

theorem energy_self (u : SpaceOfForm) : E (extendEnergy u) (extendEnergy u) = energy u u := by
  have h₁ := OriginalHeatEnergy.tendsto_finiteEnergy μ q hc hn hm hs (1/2) C upper semigroup u
  have h₂ := OriginalHeatEnergy.tendsto_finiteEnergy ν p hd kn km ks ((1:ℕ)/2) D ku S (extendEnergy u)
  change Tendsto (fun t : ℝ ↦ SemigroupEnergyEstimates.finiteEnergy P t (J (extendEnergy u)))
    (𝓝[>] 0) (𝓝 (E (extendEnergy u) (extendEnergy u))) at h₂
  simp only [inclusion_extend,← finiteEnergy_eq] at h₂
  exact tendsto_nhds_unique h₂ h₁

theorem norm_extend (u : SpaceOfForm) : ‖extendEnergy u‖ = ‖u‖ := by
  have h := OriginalHeatEnergy.norm_sq ν p hd kn km ks ((1:ℕ)/2) D ku S (extendEnergy u)
  change ‖extendEnergy u‖^2 = ‖J (extendEnergy u)‖^2 + E (extendEnergy u) (extendEnergy u) at h
  rw [inclusion_extend,isometry.norm_map,energy_self,← norm_sq u] at h
  nlinarith [norm_nonneg u,norm_nonneg (extendEnergy u)]

/-- The shifted energy embedding is linear and isometric. -/
def energyIsometry : SpaceOfForm →ₗᵢ[ℝ] EuclideanGaussianClosedForm.SpaceOfForm 1 where
  toFun := extendEnergy
  map_add' u v := by
    apply EuclideanGaussianSchwartzForm.injective_inclusion 1
    simp only [inclusion_extend,map_add]
  map_smul' r u := by
    apply EuclideanGaussianSchwartzForm.injective_inclusion 1
    simp only [inclusion_extend,map_smul, RingHom.id_apply]
  norm_map' := norm_extend

theorem energy_bilinear (u v : SpaceOfForm) :
    E (extendEnergy u) (extendEnergy v) = energy u v := by
  change inner ℝ (energyIsometry u) (energyIsometry v) - inner ℝ (J (extendEnergy u)) (J (extendEnergy v)) =
    inner ℝ u v - inner ℝ (j u) (j v)
  rw [energyIsometry.inner_map_map,inclusion_extend,inclusion_extend,inner_isometry]

theorem exists_preimage (v : EuclideanGaussianClosedForm.SpaceOfForm 1)
    (he : IsEven (J v)) : ∃ u : SpaceOfForm, extendEnergy u = v := by
  obtain ⟨f,hf⟩ := (mem_range_isometry_iff (J v)).mpr he
  obtain ⟨u,hu⟩ := (mem_range f).mpr ⟨v,hf.symm⟩
  refine ⟨u,EuclideanGaussianSchwartzForm.injective_inclusion 1 ?_⟩
  rw [inclusion_extend,hu,hf]

end BCCK.ClosedHalfLineEvenEnergy
