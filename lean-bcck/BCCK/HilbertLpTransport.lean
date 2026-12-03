module

public import PAM.TensorCompletion
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable

/-! # Actual pointwise onto Hilbert transport of L² classes

The pointwise inverse is proved on original representatives. Restriction to
any coarser measurable subspace is onto, without separability assumptions.
-/

@[expose] public section
open MeasureTheory
noncomputable section
namespace BCCK.HilbertLpTransport
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {X : Type*} (m : MeasurableSpace X) [MeasurableSpace X] (ν : Measure X) (J : E ≃ₗᵢ[ℝ] F)

/-- Actual inverse of the original pointwise L² map. -/
theorem inverse (f : Lp E 2 ν) :
    PAM.TensorCompletion.mapLp ν J.symm.toLinearIsometry
      (PAM.TensorCompletion.mapLp ν J.toLinearIsometry f) = f := by
  apply Lp.ext
  filter_upwards [PAM.TensorCompletion.mapLp_ae_eq ν J.symm.toLinearIsometry
    (PAM.TensorCompletion.mapLp ν J.toLinearIsometry f),
    PAM.TensorCompletion.mapLp_ae_eq ν J.toLinearIsometry f] with x hx hy
  exact hx.trans ((congrArg J.symm hy).trans (J.symm_apply_apply (f x)))

/-- Genuine onto L² equivalence on the unchanged original measure. -/
def equivalence : Lp E 2 ν ≃ₗᵢ[ℝ] Lp F 2 ν :=
  LinearIsometryEquiv.ofSurjective (PAM.TensorCompletion.mapLp ν J.toLinearIsometry)
    (fun f ↦ ⟨PAM.TensorCompletion.mapLp ν J.symm.toLinearIsometry f,
      by simpa only [LinearIsometryEquiv.symm_symm] using inverse ν J.symm f⟩)

/-- The onto map keeps the literal pointwise isometry of the original representative. -/
theorem equivalence_ae (f : Lp E 2 ν) :
    equivalence ν J f =ᵐ[ν] (fun x ↦ J (f x)) :=
  PAM.TensorCompletion.mapLp_ae_eq ν J.toLinearIsometry f

/-- Every coarser measurable L² subspace is preserved by actual pointwise transport. -/
def measurableMap :
    lpMeas E ℝ m 2 ν →ₗᵢ[ℝ] lpMeas F ℝ m 2 ν where
  toFun f := ⟨equivalence ν J f.val,
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((J.continuous.comp_aestronglyMeasurable
        (mem_lpMeas_iff_aestronglyMeasurable.mp f.property)).congr
          (equivalence_ae ν J f.val).symm)⟩
  map_add' f g := Subtype.ext ((equivalence ν J).map_add f.val g.val)
  map_smul' c f := Subtype.ext ((equivalence ν J).map_smul c f.val)
  norm_map' f := (equivalence ν J).norm_map f.val

/-- Onto transport on any original coarser measurable L² subspace. -/
def measurableEquivalence :
    lpMeas E ℝ m 2 ν ≃ₗᵢ[ℝ] lpMeas F ℝ m 2 ν :=
  LinearIsometryEquiv.ofSurjective (measurableMap m ν J) (fun f ↦
    ⟨measurableMap m ν J.symm f, Subtype.ext (by
      change PAM.TensorCompletion.mapLp ν J.toLinearIsometry
        (PAM.TensorCompletion.mapLp ν J.symm.toLinearIsometry f.val) = f.val
      simpa only [LinearIsometryEquiv.symm_symm] using inverse ν J.symm f.val)⟩)
end BCCK.HilbertLpTransport
