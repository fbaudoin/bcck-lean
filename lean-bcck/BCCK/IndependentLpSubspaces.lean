module
public import BCCK.IndependentLpProduct
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable

/-! # Actual products of independent original square-integrable sigma-subspaces -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace BCCK.IndependentLpSubspaces

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] (P : Measure Ω)
  (m₁ m₂ : MeasurableSpace Ω) (hi : Indep m₁ m₂ P)

local notation "F" => @lpMeas Ω ℝ ℝ _ _ _ m₁ m₀ 2 P
local notation "G" => @lpMeas Ω ℝ ℝ _ _ _ m₂ m₀ 2 P
local notation "L" => @Lp Ω ℝ m₀ _ 2 P

include hi in
/-- Independent sigma algebras give independence of the actual original L² representatives. -/
theorem indep (u : F) (v : G) : IndepFun (u : Ω → ℝ) (v : Ω → ℝ) P := by
  let : MeasurableSpace Ω := m₀
  have hu : AEStronglyMeasurable[m₁] (u.val : Ω → ℝ) P := u.property
  have hv : AEStronglyMeasurable[m₂] (v.val : Ω → ℝ) P := v.property
  have h : IndepFun (hu.mk u.val) (hv.mk v.val) P :=
    indep_of_indep_of_le hi hu.measurable_mk.comap_le hv.measurable_mk.comap_le
  exact h.congr hu.ae_eq_mk.symm hv.ae_eq_mk.symm

include hi
/-- The pointwise product is genuinely square-integrable on the original probability space. -/
theorem memLp_product (u : F) (v : G) : MemLp (fun ω ↦ u.val ω * v.val ω) 2 P :=
  @IndependentLpProduct.memLp_mul Ω m₀ P _ _ (Lp.memLp u.val) (Lp.memLp v.val) (@indep Ω m₀ P m₁ m₂ hi u v)

/-- The actual product class on the original samples. -/
def product (u : F) (v : G) : L := (@memLp_product Ω m₀ P m₁ m₂ hi u v).toLp _

/-- Its genuinely original pointwise representative. -/
theorem product_ae (u : F) (v : G) : (@product Ω m₀ P m₁ m₂ hi u v : Ω → ℝ) =ᵐ[P]
    (fun ω ↦ u.val ω * v.val ω) := (@memLp_product Ω m₀ P m₁ m₂ hi u v).coeFn_toLp

/-- The exact product norm follows from independence. -/
theorem norm_product (u : F) (v : G) : ‖@product Ω m₀ P m₁ m₂ hi u v‖ = ‖u‖ * ‖v‖ := by
  let : MeasurableSpace Ω := m₀
  unfold product
  rw [Lp.norm_toLp, @IndependentLpProduct.eLpNorm_mul Ω m₀ P _ _
    (Lp.aestronglyMeasurable u.val) (Lp.aestronglyMeasurable v.val) (@indep Ω m₀ P m₁ m₂ hi u v),
    ENNReal.toReal_mul]
  rfl

local notation "Pdt" => @product Ω m₀ P m₁ m₂ hi
local notation "Rep" => @product_ae Ω m₀ P m₁ m₂ hi

theorem product_add_left (u w : F) (v : G) : Pdt (u+w) v = Pdt u v + Pdt w v := by
  apply Lp.ext
  filter_upwards [Rep (u+w) v,Rep u v,Rep w v,Lp.coeFn_add u.val w.val,
    Lp.coeFn_add (Pdt u v) (Pdt w v)] with ω h hu hw ha hs
  rw [h,hs,Pi.add_apply,hu,hw]
  change (u.val+w.val) ω * v.val ω = _
  rw [ha,Pi.add_apply,add_mul]

theorem product_add_right (u : F) (v w : G) : Pdt u (v+w) = Pdt u v + Pdt u w := by
  apply Lp.ext
  filter_upwards [Rep u (v+w),Rep u v,Rep u w,Lp.coeFn_add v.val w.val,
    Lp.coeFn_add (Pdt u v) (Pdt u w)] with ω h hv hw ha hs
  rw [h,hs,Pi.add_apply,hv,hw]
  change u.val ω * (v.val+w.val) ω = _
  rw [ha,Pi.add_apply,mul_add]

theorem product_smul_left (a : ℝ) (u : F) (v : G) : Pdt (a • u) v = a • Pdt u v := by
  apply Lp.ext
  filter_upwards [Rep (a • u) v,Rep u v,Lp.coeFn_smul a u.val,Lp.coeFn_smul a (Pdt u v)]
    with ω h hu ha hs
  rw [h,hs,Pi.smul_apply,hu]
  change (a • u.val) ω * v.val ω = _
  rw [ha,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc]

theorem product_smul_right (a : ℝ) (u : F) (v : G) : Pdt u (a • v) = a • Pdt u v := by
  apply Lp.ext
  filter_upwards [Rep u (a • v),Rep u v,Lp.coeFn_smul a v.val,Lp.coeFn_smul a (Pdt u v)]
    with ω h hu ha hs
  rw [h,hs,Pi.smul_apply,hu]
  change u.val ω * (a • v.val) ω = _
  rw [ha,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

/-- The actual original independent product is bilinear. -/
def bilinear : F →ₗ[ℝ] G →ₗ[ℝ] L :=
  LinearMap.mk₂ ℝ Pdt (@product_add_left Ω m₀ P m₁ m₂ hi)
    (@product_smul_left Ω m₀ P m₁ m₂ hi) (@product_add_right Ω m₀ P m₁ m₂ hi)
    (@product_smul_right Ω m₀ P m₁ m₂ hi)

/-- Exact norm factorization makes the original independent product jointly continuous. -/
def continuousBilinear : F →L[ℝ] G →L[ℝ] L :=
  (@bilinear Ω m₀ P m₁ m₂ hi).mkContinuous₂ 1 (fun u v ↦ by
    change ‖Pdt u v‖ ≤ 1 * ‖u‖ * ‖v‖
    rw [@norm_product Ω m₀ P m₁ m₂ hi,one_mul])

end BCCK.IndependentLpSubspaces
