module

public import PAM.SelfAdjointSpectralMeasure
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! # Actual partial inverses of positive continuous-functional-calculus powers

The inverse is a partially defined linear operator on the actual range of the
positive power. It is not the bounded continuous-functional-calculus negative
power at a spectrum containing zero. Kernel triviality is a stated generic
foundation hypothesis; graph applications must discharge it independently.
-/

@[expose] public section
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section

namespace PAM.PositivePowerInverse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance : ContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus (A := H →L[ℂ] H)

local instance : NormedAlgebra ℝ (H →L[ℂ] H) :=
  { ContinuousLinearMap.toNormedSpace, ContinuousLinearMap.algebra with }

local instance : StarModule ℝ (H →L[ℂ] H) where
  star_smul r T := by
    change star ((r : ℂ) • T) = (r : ℂ) • star T
    rw [star_smul, Complex.star_def, Complex.conj_ofReal]

local instance spectrumCompact (A : H →L[ℂ] H) : CompactSpace (spectrum ℝ A) :=
  isCompact_iff_compactSpace.mp (ContinuousFunctionalCalculus.isCompact_spectrum A)

/-- The existing actual bounded positive power, before taking any inverse. -/
def power (A : H →L[ℂ] H) (α : ℝ) : H →L[ℂ] H := CFC.rpow A α

theorem power_nonneg (A : H →L[ℂ] H) (α : ℝ) : 0 ≤ power A α := CFC.rpow_nonneg

theorem power_selfAdjoint (A : H →L[ℂ] H) (α : ℝ) : IsSelfAdjoint (power A α) :=
  IsSelfAdjoint.of_nonneg (power_nonneg A α)

/-- A continuous scalar multiplier has its exact squared spectral norm on each vector. -/
theorem norm_cfcHom_apply_sq (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (f : C(spectrum ℝ A, ℝ)) (u : H) :
    ‖cfcHom hA f u‖ ^ 2 =
      ∫ ξ, (f ξ) ^ 2 ∂SelfAdjointSpectralMeasure.spectrumMeasure A hA u := by
  have hs := (cfcHom_predicate hA f).isSymmetric u (cfcHom hA f u)
  have hr := congrArg Complex.re hs
  change (inner ℂ (cfcHom hA f u) (cfcHom hA f u)).re =
    (inner ℂ u (cfcHom hA f (cfcHom hA f u))).re at hr
  have hi := SelfAdjointSpectralMeasure.integral_continuous A hA u (f * f)
  rw [map_mul] at hi
  change (∫ ξ, f ξ * f ξ ∂SelfAdjointSpectralMeasure.spectrumMeasure A hA u) =
    (inner ℂ u (cfcHom hA f (cfcHom hA f u))).re at hi
  rw [← hr] at hi
  calc
    _ = (inner ℂ (cfcHom hA f u) (cfcHom hA f u)).re :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) (cfcHom hA f u)).symm
    _ = _ := by simpa only [pow_two] using hi.symm

/-- Positive powers retain the exact actual scalar spectral measure norm formula. -/
theorem norm_power_apply_sq (A : H →L[ℂ] H) (hpos : 0 ≤ A)
    (α : ℝ) (hα : 0 < α) (u : H) :
    ‖power A α u‖ ^ 2 = ∫ ξ : spectrum ℝ A, ((ξ : ℝ) ^ α) ^ 2
      ∂SelfAdjointSpectralMeasure.spectrumMeasure A (IsSelfAdjoint.of_nonneg hpos) u := by
  have hA := IsSelfAdjoint.of_nonneg hpos
  change ‖(A ^ α) u‖ ^ 2 = _
  rw [CFC.rpow_eq_cfc_real hpos,
    cfc_apply (fun ξ : ℝ ↦ ξ ^ α) A hA (Real.continuous_rpow_const hα.le).continuousOn]
  exact norm_cfcHom_apply_sq A hA
    ⟨fun ξ ↦ (ξ : ℝ) ^ α, (Real.continuous_rpow_const hα.le).comp continuous_subtype_val⟩ u

/-- Every positive power of an injective nonnegative operator is injective.
No positive spectral gap or bounded inverse is assumed. -/
theorem ker_power_eq_bot (A : H →L[ℂ] H) (hpos : 0 ≤ A) (hker : A.ker = ⊥)
    (α : ℝ) (hα : 0 < α) : (power A α).ker = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  change power A α u = 0 at hu
  let hA := IsSelfAdjoint.of_nonneg hpos
  let ν := SelfAdjointSpectralMeasure.spectrumMeasure A hA u
  have hp : (∫ ξ : spectrum ℝ A, ((ξ : ℝ) ^ α) ^ 2 ∂ν) = 0 := by
    rw [← norm_power_apply_sq A hpos α hα u, hu]
    simp
  have hi : Integrable (fun ξ : spectrum ℝ A ↦ ((ξ : ℝ) ^ α) ^ 2) ν :=
    ((Real.continuous_rpow_const hα.le).comp continuous_subtype_val).pow 2
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hi).mp hp
  have hz : ∀ᵐ ξ : spectrum ℝ A ∂ν, (ξ : ℝ) = 0 := by
    filter_upwards [hae] with ξ hξ
    have hpow : (ξ : ℝ) ^ α = 0 := (sq_eq_zero_iff).mp hξ
    by_contra hne
    have hξpos : 0 < (ξ : ℝ) :=
      lt_of_le_of_ne (spectrum_nonneg_of_nonneg hpos ξ.property) (Ne.symm hne)
    exact (Real.rpow_pos_of_pos hξpos α).ne' hpow
  have hnorm : ‖A u‖ ^ 2 = ∫ ξ : spectrum ℝ A, (ξ : ℝ) ^ 2 ∂ν := by
    have h := norm_cfcHom_apply_sq A hA ((ContinuousMap.id ℝ).restrict (spectrum ℝ A)) u
    rw [cfcHom_id] at h
    exact h
  have hAu : A u = 0 := by
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [hnorm]
    calc
      _ = ∫ _ξ : spectrum ℝ A, (0 : ℝ) ∂ν := by
        apply integral_congr_ae
        filter_upwards [hz] with ξ hξ
        simp only [hξ, zero_pow (by decide : 2 ≠ 0)]
      _ = 0 := integral_zero _ _
  exact (LinearMap.ker_eq_bot'.mp hker) u hAu

/-- The positive power as an actual whole-domain partial linear map. -/
def forward (A : H →L[ℂ] H) (α : ℝ) : H →ₗ.[ℂ] H :=
  (power A α).toLinearMap.toPMap ⊤

/-- The actual partial inverse, whose domain will be its genuine range. -/
def inverse (A : H →L[ℂ] H) (α : ℝ) : H →ₗ.[ℂ] H := (forward A α).inverse

/-- The inverse domain is the actual range of the positive power. -/
theorem inverse_domain (A : H →L[ℂ] H) (α : ℝ) :
    (inverse A α).domain = (power A α).range := by
  rw [inverse, LinearPMap.inverse_domain]
  ext u
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨⟨v, Submodule.mem_top⟩, hv⟩

theorem forward_ker_eq_bot (A : H →L[ℂ] H) (hpos : 0 ≤ A) (hker : A.ker = ⊥)
    (α : ℝ) (hα : 0 < α) : (forward A α).ker = ⊥ := by
  rw [forward, LinearMap.toPMap_ker, top_inf_eq]
  exact ker_power_eq_bot A hpos hker α hα

/-- The actual inverse undoes the positive power on every vector. -/
theorem inverse_apply_power (A : H →L[ℂ] H) (hpos : 0 ≤ A) (hker : A.ker = ⊥)
    (α : ℝ) (hα : 0 < α) (u : H) :
    inverse A α ⟨power A α u, by rw [inverse_domain]; exact ⟨u, rfl⟩⟩ = u :=
  LinearPMap.inverse_apply_eq (forward_ker_eq_bot A hpos hker α hα)
    (x := ⟨u, Submodule.mem_top⟩) rfl

/-- The whole-domain positive-power graph is closed by continuity. -/
theorem forward_closed (A : H →L[ℂ] H) (α : ℝ) : (forward A α).IsClosed := by
  have he : ((forward A α).graph : Set (H × H)) = {p | power A α p.1 = p.2} := by
    ext p
    change p ∈ (forward A α).graph ↔ power A α p.1 = p.2
    rw [LinearPMap.mem_graph_iff]
    constructor
    · rintro ⟨u, hu, h⟩
      change power A α (u : H) = p.2 at h
      rw [hu] at h
      exact h
    · intro h
      exact ⟨⟨p.1, Submodule.mem_top⟩, rfl, h⟩
  change IsClosed ((forward A α).graph : Set (H × H))
  rw [he]
  exact isClosed_eq ((power A α).continuous.comp continuous_fst) continuous_snd

/-- The actual inverse is closed even when it is unbounded. -/
theorem inverse_closed (A : H →L[ℂ] H) (hpos : 0 ≤ A) (hker : A.ker = ⊥)
    (α : ℝ) (hα : 0 < α) : (inverse A α).IsClosed :=
  (LinearPMap.inverse_closed_iff (forward_ker_eq_bot A hpos hker α hα)).mpr (forward_closed A α)

/-- The positive power also undoes its actual inverse on the entire inverse domain. -/
theorem power_apply_inverse (A : H →L[ℂ] H) (hpos : 0 ≤ A) (hker : A.ker = ⊥)
    (α : ℝ) (hα : 0 < α) (u : (inverse A α).domain) :
    power A α (inverse A α u) = (u : H) := by
  have hu : (u : H) ∈ (power A α).range := by
    rw [← inverse_domain]
    exact u.property
  obtain ⟨v, hv⟩ := hu
  have hinv : inverse A α u = v :=
    LinearPMap.inverse_apply_eq (forward_ker_eq_bot A hpos hker α hα)
      (x := ⟨v, Submodule.mem_top⟩) hv
  rw [hinv]
  exact hv

/-- The inverse domain is dense; no bounded inverse or closed range is assumed. -/
theorem inverse_domain_dense (A : H →L[ℂ] H) (hpos : 0 ≤ A) (hker : A.ker = ⊥)
    (α : ℝ) (hα : 0 < α) : Dense ((inverse A α).domain : Set H) := by
  rw [inverse_domain, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, ContinuousLinearMap.orthogonal_range,
    (power_selfAdjoint A α).adjoint_eq, ker_power_eq_bot A hpos hker α hα]

/-- The actual densely defined inverse is a formal adjoint of itself. -/
theorem inverse_formalSelfAdjoint (A : H →L[ℂ] H) (hpos : 0 ≤ A) (hker : A.ker = ⊥)
    (α : ℝ) (hα : 0 < α) : (inverse A α).IsFormalAdjoint (inverse A α) := by
  intro u v
  rw [← power_apply_inverse A hpos hker α hα v,
    ← power_apply_inverse A hpos hker α hα u]
  exact ((power_selfAdjoint A α).isSymmetric (inverse A α u) (inverse A α v)).symm

/-- The actual inverse is self-adjoint as a densely defined partial operator. -/
theorem inverse_selfAdjoint (A : H →L[ℂ] H) (hpos : 0 ≤ A) (hker : A.ker = ⊥)
    (α : ℝ) (hα : 0 < α) : IsSelfAdjoint (inverse A α) := by
  let T := inverse A α
  have hd : Dense (T.domain : Set H) := inverse_domain_dense A hpos hker α hα
  have hf : T.IsFormalAdjoint T := inverse_formalSelfAdjoint A hpos hker α hα
  have hle : T ≤ T.adjoint := LinearPMap.IsFormalAdjoint.le_adjoint hd hf
  have hrev : T.adjoint.domain ≤ T.domain := by
    intro y hy
    let z : T.adjoint.domain := ⟨y, hy⟩
    have hp : power A α (T.adjoint z) = y := by
      apply ext_inner_right ℂ
      intro v
      let w : T.domain := ⟨power A α v, by rw [inverse_domain]; exact ⟨v, rfl⟩⟩
      have hh := LinearPMap.adjoint_isFormalAdjoint (T := T) hd z w
      change inner ℂ (T.adjoint z) (power A α v) =
        inner ℂ y (inverse A α ⟨power A α v, w.property⟩) at hh
      rw [inverse_apply_power A hpos hker α hα] at hh
      exact ((power_selfAdjoint A α).isSymmetric (T.adjoint z) v).trans hh
    change y ∈ (inverse A α).domain
    rw [inverse_domain]
    exact ⟨T.adjoint z, hp⟩
  have he : T = T.adjoint := LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 hrev)
  exact LinearPMap.isSelfAdjoint_def.mpr he.symm

end PAM.PositivePowerInverse
