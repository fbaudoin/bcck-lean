module
public import BCCK.ClosedHalfLineEvenEnergy
public import BCCK.EuclideanGaussianStrongLocality
public import BCCK.SourceDirichletFormContract

/-! # Essential-support strong locality for the reflected Gaussian form -/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ClosedHalfLineClosedForm

open NestedIntervalReflectedLaw NestedIntervalReflectedDensity
open ClosedHalfLineEvenExtension ClosedHalfLineEvenEnergy
local notation "X" => HalfLine
local notation "μ" => ClosedHalfLineLebesgue.measure
local notation "ν" => (volume : Measure Line)
local notation "j" => ClosedHalfLineClosedForm.inclusion
local notation "J" => EuclideanGaussianClosedForm.inclusion 1

theorem compact_fold_preimage (K : Set X) (hK : IsCompact K) : IsCompact (fold ⁻¹' K) := by
  let a : X → Line := fun y ↦ axis y
  have ha : Continuous a := continuous_axis.comp continuous_subtype_val
  have h : fold ⁻¹' K = a '' K ∪ (fun y ↦ -a y) '' K := by
    ext z
    constructor
    · intro hz
      rcases axis_fold_eq z with hz' | hz'
      · exact Or.inl ⟨fold z,hz,hz'⟩
      · exact Or.inr ⟨fold z,hz,by change -(axis (fold z)) = z; rw [hz',neg_neg]⟩
    · rintro (⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩)
      · change fold (axis y) ∈ K
        rwa [fold_axis]
      · change fold (-(axis y)) ∈ K
        rwa [fold_neg,fold_axis]
  rw [h]
  exact (hK.image ha).union (hK.image ha.neg)

theorem strongLocality (u v : SpaceOfForm) (K U : Set X) (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) (c : ℝ)
    (hconst : ∀ᵐ x ∂μ, x ∈ U → j u x = c)
    (hsupp : ∀ᵐ x ∂μ, x ∉ K → j v x = 0) :
    energy u v = 0 := by
  have hU' : IsOpen (fold ⁻¹' U) := hU.preimage continuous_fold
  have hKU' : fold ⁻¹' K ⊆ fold ⁻¹' U := preimage_mono hKU
  have he (w : SpaceOfForm) : (J (extendEnergy w) : Line → ℝ) =ᵐ[ν]
      fun x ↦ (Real.sqrt 2)⁻¹ * j w (fold x) := by
    rw [inclusion_extend]
    exact coe_isometry (j w)
  have h₁ : ∀ᵐ z ∂ν, z ∈ fold ⁻¹' U → J (extendEnergy u) z = (Real.sqrt 2)⁻¹*c := by
    filter_upwards [he u,quasi_fold.ae hconst] with z hz hzu hmem
    rw [hz,hzu hmem]
  have h₂ : ∀ᵐ z ∂ν, z ∉ fold ⁻¹' K → J (extendEnergy v) z = 0 := by
    filter_upwards [he v,quasi_fold.ae hsupp] with z hz hzv hmem
    rw [hz,hzv hmem,mul_zero]
  rw [← energy_bilinear]
  exact EuclideanGaussianStrongLocality.strongLocality 1 (extendEnergy u) (extendEnergy v)
    (fold ⁻¹' K) (fold ⁻¹' U) (compact_fold_preimage K hK) hU' hKU' ((Real.sqrt 2)⁻¹*c) h₁ h₂

theorem stronglyLocal : SourceDirichletFormContract.StronglyLocal μ j := by
  intro u v _hv₁ hv₂ U hU hKU c hc
  exact strongLocality u v _ U hv₂ hU hKU c hc
    (SourceDirichletFormContract.ae_zero_off_support μ (j v))

theorem dirichlet : SourceDirichletFormContract.Dirichlet μ j := by
  refine ⟨injective_inclusion,dense_inclusion,?_,?_⟩
  · intro u
    exact ResolventEnergySpace.completedEnergy_nonneg _ _ _ _ u
  · intro u
    let φ := fun x : ℝ ↦ max 0 (min x 1)
    have hφ : LipschitzWith 1 φ := (LipschitzWith.id.min_const 1).const_max 0
    exact normal_contraction φ hφ (by norm_num [φ]) u

end BCCK.ClosedHalfLineClosedForm
