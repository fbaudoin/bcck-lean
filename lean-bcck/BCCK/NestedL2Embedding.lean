module

public import BCCK.NestedL2Representative
public import Mathlib.Analysis.Normed.Operator.Extend

/-! # An actual isometric embedding of nested L² into product L²

Extend jointly measurable elementary representatives along the proved dense
original simple-function subspace. Surjectivity is a separate obligation.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.NestedL2Embedding
open NestedL2Representative
variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
  (ν : Measure T) (μ : Measure X) [SFinite ν] [SFinite μ]

omit [SFinite ν] in
/-- Almost-everywhere equality of elementary time classes gives equality of physical fields. -/
theorem physical_congr (G J : SimpleFunc T (Lp ℝ 2 μ)) (h : G =ᵐ[ν] J) :
    physical μ G =ᵐ[ν.prod μ] physical μ J := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (measurable_physical μ G) (measurable_physical μ J))).mpr
  filter_upwards [h] with t ht
  exact Filter.Eventually.of_forall (fun x ↦ by simp only [physical, ht])

attribute [local instance] Lp.simpleFunc.smul Lp.simpleFunc.module
  Lp.simpleFunc.isBoundedSMul Lp.simpleFunc.normedSpace

/-- The actual elementary map uses genuine spatial representatives and their product-L² class. -/
def elementary (f : Lp.simpleFunc (Lp ℝ 2 μ) 2 ν) : Lp ℝ 2 (ν.prod μ) :=
  realize ν μ (Lp.simpleFunc.toSimpleFunc f) (Lp.simpleFunc.memLp f)

omit [SFinite ν] in
/-- The elementary map preserves sums independently of chosen simple representatives. -/
theorem elementary_add (f g : Lp.simpleFunc (Lp ℝ 2 μ) 2 ν) :
    elementary ν μ (f + g) = elementary ν μ f + elementary ν μ g := by
  apply Lp.ext
  filter_upwards [realize_ae ν μ (Lp.simpleFunc.toSimpleFunc (f + g)) _,
    realize_ae ν μ (Lp.simpleFunc.toSimpleFunc f) _,
    realize_ae ν μ (Lp.simpleFunc.toSimpleFunc g) _,
    Lp.coeFn_add (elementary ν μ f) (elementary ν μ g),
    physical_congr ν μ (Lp.simpleFunc.toSimpleFunc (f + g))
      (Lp.simpleFunc.toSimpleFunc f + Lp.simpleFunc.toSimpleFunc g)
      (Lp.simpleFunc.add_toSimpleFunc f g),
    physical_add_ae ν μ (Lp.simpleFunc.toSimpleFunc f) (Lp.simpleFunc.toSimpleFunc g)]
    with p hsum hf hg hadd hc ha
  change elementary ν μ (f + g) p = (elementary ν μ f + elementary ν μ g) p
  change elementary ν μ (f + g) p = _ at hsum
  change elementary ν μ f p = _ at hf
  change elementary ν μ g p = _ at hg
  rw [hsum, hc, ha, hadd]
  simp only [Pi.add_apply, hf, hg]

omit [SFinite ν] in
/-- The elementary map preserves real scalar multiplication. -/
theorem elementary_smul (c : ℝ) (f : Lp.simpleFunc (Lp ℝ 2 μ) 2 ν) :
    elementary ν μ (c • f) = c • elementary ν μ f := by
  apply Lp.ext
  filter_upwards [realize_ae ν μ (Lp.simpleFunc.toSimpleFunc (c • f)) _,
    realize_ae ν μ (Lp.simpleFunc.toSimpleFunc f) _,
    Lp.coeFn_smul c (elementary ν μ f),
    physical_congr ν μ (Lp.simpleFunc.toSimpleFunc (c • f))
      (c • Lp.simpleFunc.toSimpleFunc f) (Lp.simpleFunc.smul_toSimpleFunc c f),
    physical_smul_ae ν μ c (Lp.simpleFunc.toSimpleFunc f)] with p hcf hf hsm hc hs
  change elementary ν μ (c • f) p = _ at hcf
  change elementary ν μ f p = _ at hf
  rw [hcf, hc, hs, hsm]
  simp only [Pi.smul_apply, smul_eq_mul, hf]

/-- The inclusion is the original dense elementary subspace of nested L². -/
def inclusion : Lp.simpleFunc (Lp ℝ 2 μ) 2 ν →ₗ[ℝ] Lp (Lp ℝ 2 μ) 2 ν where
  toFun f := f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The jointly measurable elementary realization is a genuine real linear map. -/
def elementaryLinear : Lp.simpleFunc (Lp ℝ 2 μ) 2 ν →ₗ[ℝ] Lp ℝ 2 (ν.prod μ) where
  toFun := elementary ν μ
  map_add' := elementary_add ν μ
  map_smul' c f := by simpa only [RingHom.id_apply] using elementary_smul ν μ c f

/-- Exact elementary norm equality on the original two measures. -/
theorem norm_elementary (f : Lp.simpleFunc (Lp ℝ 2 μ) 2 ν) :
    ‖elementaryLinear ν μ f‖ = ‖inclusion ν μ f‖ := by
  have h := norm_realize ν μ (Lp.simpleFunc.toSimpleFunc f) (Lp.simpleFunc.memLp f)
  change ‖elementary ν μ f‖ = _ at h
  have he : (Lp.simpleFunc.memLp f).toLp (Lp.simpleFunc.toSimpleFunc f) =
      (f : Lp (Lp ℝ 2 μ) 2 ν) :=
    congrArg (fun g : Lp.simpleFunc (Lp ℝ 2 μ) 2 ν ↦ (g : Lp (Lp ℝ 2 μ) 2 ν))
      (Lp.simpleFunc.toLp_toSimpleFunc f)
  rw [he] at h
  exact h

/-- Canonical isometric embedding constructed by actual dense elementary extension. -/
def embedding : Lp (Lp ℝ 2 μ) 2 ν →ₗᵢ[ℝ] Lp ℝ 2 (ν.prod μ) :=
  (elementaryLinear ν μ).extendOfIsometry
    (show DenseRange (inclusion ν μ) from Lp.simpleFunc.denseRange (by norm_num))
    (norm_elementary ν μ)

/-- Agreement with every original elementary field. -/
theorem embedding_elementary (f : Lp.simpleFunc (Lp ℝ 2 μ) 2 ν) :
    embedding ν μ (f : Lp (Lp ℝ 2 μ) 2 ν) = elementary ν μ f :=
  (elementaryLinear ν μ).extendOfIsometry_eq
    (show DenseRange (inclusion ν μ) from Lp.simpleFunc.denseRange (by norm_num))
    (norm_elementary ν μ) f

end BCCK.NestedL2Embedding
