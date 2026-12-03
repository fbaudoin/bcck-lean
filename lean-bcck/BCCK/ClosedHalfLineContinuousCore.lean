module
public import BCCK.ClosedHalfLineLocality
public import BCCK.EuclideanGaussianTestFunctions
public import BCCK.EuclideanGaussianEvenSmoothCore

/-! # Compact continuous representatives on the reflecting half-line -/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal ContDiff
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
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
local notation "a" => (fun y : X ↦ axis y)

private theorem closedEmbedding_axis : Topology.IsClosedEmbedding a :=
  axisIso.toHomeomorph.isClosedEmbedding.comp isClosed_Ici.isClosedEmbedding_subtypeVal

private theorem support_fold {f : X → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (f ∘ fold) := by
  apply (compact_fold_preimage (tsupport f) hf).of_isClosed_subset isClosed_closure
  apply closure_minimal
  · intro x hx
    exact subset_closure hx
  · exact isClosed_closure.preimage continuous_fold

/-- An even line form with a compact continuous representative gives such a half-line form. -/
theorem preimage_core (v : EuclideanGaussianClosedForm.SpaceOfForm 1)
    (he : IsEven (J v)) (g : Line → ℝ) (hg : (J v : Line → ℝ) =ᵐ[ν] g)
    (hgc : Continuous g) (hgcs : HasCompactSupport g) :
    ∃ u : SpaceOfForm, extendEnergy u = v ∧
      (j u : X → ℝ) =ᵐ[μ] (fun x ↦ Real.sqrt 2 * g (axis x)) ∧
      Continuous (fun x : X ↦ Real.sqrt 2 * g (axis x)) ∧
      HasCompactSupport (fun x : X ↦ Real.sqrt 2 * g (axis x)) := by
  obtain ⟨u,hu⟩ := exists_preimage v he
  have hj : J v = isometry (j u) := hu ▸ inclusion_extend u
  have h := quasi_axis.ae_eq_comp ((coe_isometry (j u)).symm.trans (hj ▸ hg))
  refine ⟨u,hu,?_,continuous_const.mul (hgc.comp closedEmbedding_axis.continuous),?_⟩
  · have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    filter_upwards [h] with x hx
    change (Real.sqrt 2)⁻¹ * j u (fold (axis x)) = g (axis x) at hx
    rw [fold_axis] at hx
    rw [← hx,← mul_assoc,mul_inv_cancel₀ hs,one_mul]
  · exact (hgcs.comp_isClosedEmbedding closedEmbedding_axis).comp_left (mul_zero _)

private theorem isEven_of_representative (v : EuclideanGaussianClosedForm.SpaceOfForm 1)
    (g : Line → ℝ) (hg : (J v : Line → ℝ) =ᵐ[ν] g) (he : ∀ x, g (-x) = g x) :
    IsEven (J v) := by
  have hn : MeasurePreserving (fun x : Line ↦ -x) ν ν :=
    (LinearIsometryEquiv.neg ℝ : Line ≃ₗᵢ[ℝ] Line).measurePreserving
  filter_upwards [hg,hn.quasiMeasurePreserving.ae_eq_comp hg] with x hx hx'
  exact hx'.trans ((he x).trans hx.symm)

theorem uniform_density (f : X → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (u : SpaceOfForm) (g : X → ℝ), (j u : X → ℝ) =ᵐ[μ] g ∧ Continuous g ∧
      HasCompactSupport g ∧ ∀ x, |g x-f x| < ε := by
  let d := Real.sqrt 2
  have hd : 0 < d := Real.sqrt_pos.2 (by norm_num)
  let F : Line → ℝ := fun x ↦ d⁻¹*f (fold x)
  have hF : Continuous F := continuous_const.mul (hf.comp continuous_fold)
  have hFc : HasCompactSupport F := (support_fold hfc).comp_left (mul_zero _)
  obtain ⟨_,g,_,hg,hgc,_,ha⟩ := EuclideanGaussianTestFunctions.exists_uniform_approximation 1 F hF hFc
    (ε/d) (div_pos hε hd)
  let G : Line → ℝ := fun x ↦ (g x + g (-x))/2
  have hGe (x : Line) : G (-x) = G x := by simp only [G,neg_neg,add_comm]
  have hGs : ContDiff ℝ ∞ G := (hg.add (hg.comp contDiff_neg)).div_const 2
  have hn : Topology.IsClosedEmbedding (fun x : Line ↦ -x) :=
    (LinearIsometryEquiv.neg ℝ : Line ≃ₗᵢ[ℝ] Line).toHomeomorph.isClosedEmbedding
  have hGcs : HasCompactSupport G :=
    (hgc.add (hgc.comp_isClosedEmbedding hn)).comp_left (g := fun r : ℝ ↦ r / 2) (zero_div _)
  obtain ⟨v,hv⟩ := EuclideanGaussianTestFunctions.exists_test 1 G (hGs.of_le (by simp)) hGcs
  obtain ⟨u,_,hu,hucont,huc⟩ := preimage_core v (isEven_of_representative v G hv hGe)
    G hv hGs.continuous hGcs
  refine ⟨u,_,hu,hucont,huc,fun x ↦ ?_⟩
  have hx := ha (axis x)
  have hnx := ha (-(axis x))
  simp only [F,fold_neg,fold_axis] at hx hnx
  change |d * G (axis x)-f x| < ε
  have hde : d*(d⁻¹*f x) = f x := by rw [← mul_assoc,mul_inv_cancel₀ hd.ne',one_mul]
  rw [← hde,← mul_sub, abs_mul, abs_of_pos hd, ← lt_div_iff₀' hd]
  change |(g (axis x)+g (-(axis x)))/2-d⁻¹*f x| < ε/d
  rw [show (g (axis x)+g (-(axis x)))/2-d⁻¹*f x =
    ((g (axis x)-d⁻¹*f x)+(g (-(axis x))-d⁻¹*f x))/2 by ring,abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2),div_lt_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Compact continuous representatives are dense in the actual shifted half-line form norm. -/
theorem shifted_density :
    Dense {u : SpaceOfForm | ∃ g : X → ℝ,
      (j u : X → ℝ) =ᵐ[μ] g ∧ Continuous g ∧ HasCompactSupport g} := by
  apply Metric.dense_iff.mpr
  intro u ε hε
  have he : IsEven (J (extendEnergy u)) := by
    rw [inclusion_extend]
    exact (mem_range_isometry_iff _).mp ⟨j u,rfl⟩
  obtain ⟨v,g,hv,hg,hgs,hgc,hge⟩ := EuclideanGaussianEvenForm.exists_even_compact_smooth
    (extendEnergy u) he ε hε
  obtain ⟨w,hw,hf,hfc,hfs⟩ := preimage_core v (isEven_of_representative v g hg hge) g hg
    hgs.continuous hgc
  refine ⟨w,?_,⟨_,hf,hfc,hfs⟩⟩
  change dist w u < ε
  rw [← energyIsometry.isometry.dist_eq w u]
  change dist (extendEnergy w) (extendEnergy u) < ε
  rwa [hw]

theorem regular : SourceDirichletFormContract.Regular μ j := ⟨shifted_density,uniform_density⟩

end BCCK.ClosedHalfLineClosedForm
