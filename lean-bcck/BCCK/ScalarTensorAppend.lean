module
public import BCCK.TupleAppendMeasure
public import BCCK.CompletedTensorAppend
public import BCCK.HilbertTensorTransport

/-! # Actual scalar product realized by append of completed tensors -/

@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
set_option maxHeartbeats 900000
namespace BCCK.ScalarTensorAppend
open PAM.OrderedWienerTensor

universe u
variable {X : Type u} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (J : V →ₗᵢ[ℝ] Lp ℝ 2 μ)
local notation "M" => FiniteProductL2Tensor.tupleMeasure μ

/-- Canonical scalar sections after the original spatial isometry in each slot. -/
def realization (n : ℕ) : HilbertPower V n →ₗᵢ[ℝ] Lp ℝ 2 (M n) :=
  (FiniteProductL2Tensor.equivalence μ n).toLinearIsometry.comp
    (HilbertTensorTransport.completedMap J n)
local notation "E" => realization μ J

/-- Actual scalar sections of the realized pure tape are the literal slot product. -/
theorem realization_pure_ae (n : ℕ) (u : Fin n → V) :
    E n (pureHilbert V u) =ᵐ[M n] fun z ↦ ∏ i, J (u i) (z i) := by
  change FiniteProductL2Tensor.equivalence μ n
    (HilbertTensorTransport.completedMap J n (pureHilbert V u)) =ᵐ[M n] _
  rw [HilbertTensorTransport.completedMap_pure]
  exact FiniteProductL2Tensor.equivalence_pure_ae μ n (fun i ↦ J (u i))

/-- The actual independent variables on a product measure give its scalar tensor realization. -/
def product (n m : ℕ) (u : Lp ℝ 2 (M n)) (v : Lp ℝ 2 (M m)) : Lp ℝ 2 ((M n).prod (M m)) :=
  ProductL2Tensor.equivalence (M n) (M m)
    (↑(u ⊗ₜ[ℝ] v) : Completion (Lp ℝ 2 (M n) ⊗[ℝ] Lp ℝ 2 (M m)))

theorem product_ae (n m : ℕ) (u : Lp ℝ 2 (M n)) (v : Lp ℝ 2 (M m)) :
    product μ n m u v =ᵐ[(M n).prod (M m)] fun q ↦ u q.1 * v q.2 :=
  ProductL2Tensor.equivalence_tmul_ae (M n) (M m) u v

theorem norm_product (n m : ℕ) (u : Lp ℝ 2 (M n)) (v : Lp ℝ 2 (M m)) :
    ‖product μ n m u v‖ = ‖u‖ * ‖v‖ := by
  rw [product,LinearIsometryEquiv.norm_map,Completion.norm_coe,TensorProduct.norm_tmul]

/-- The literal scalar L² product of independent coordinates is continuously bilinear. -/
def productBilinear (n m : ℕ) : Lp ℝ 2 (M n) →L[ℝ] Lp ℝ 2 (M m) →L[ℝ] Lp ℝ 2 ((M n).prod (M m)) :=
  (LinearMap.mk₂ ℝ (product μ n m)
    (by intro u w v; simp only [product, TensorProduct.add_tmul, Completion.coe_add, map_add])
    (by intro c u v; rw [product,product,← TensorProduct.smul_tmul',Completion.coe_smul,map_smul])
    (by intro u v w; simp only [product, TensorProduct.tmul_add, Completion.coe_add, map_add])
    (by intro c u v; simp only [product, TensorProduct.tmul_smul, Completion.coe_smul, map_smul])).mkContinuous₂
    1 (fun u v ↦ by
      change ‖product μ n m u v‖ ≤ 1 * ‖u‖ * ‖v‖
      rw [norm_product,one_mul])

/-- The genuine tuple pullback reassembles the independent spatial coordinates. -/
def pull (n m : ℕ) : Lp ℝ 2 ((M n).prod (M m)) →ₗᵢ[ℝ] Lp ℝ 2 (M (n+m)) :=
  Lp.compMeasurePreservingₗᵢ ℝ (TupleAppendMeasure.split n m)
    (TupleAppendMeasure.measurePreserving_split μ n m)

/-- The scalar product with the canonical prefix/suffix split of the original coordinates. -/
def field (n m : ℕ) (u : HilbertPower V n) (v : HilbertPower V m) : Lp ℝ 2 (M (n+m)) :=
  pull μ n m (product μ n m (E n u) (E m v))

theorem field_ae (n m : ℕ) (u : HilbertPower V n) (v : HilbertPower V m) :
    field μ J n m u v =ᵐ[M (n+m)] fun s ↦
      E n u (fun i ↦ s (i.castAdd m)) * E m v (fun j ↦ s (j.natAdd n)) := by
  have hm := TupleAppendMeasure.measurePreserving_split μ n m
  filter_upwards [Lp.coeFn_compMeasurePreserving (product μ n m (E n u) (E m v)) hm,
    hm.quasiMeasurePreserving.ae_eq_comp (product_ae μ n m (E n u) (E m v))] with s hs ht
  exact hs.trans (by simpa only [Function.comp_apply,TupleAppendMeasure.split_apply] using ht)

/-- Concatenation of literal pure tapes gives the two scalar products in actual slot order. -/
theorem field_pure (n m : ℕ) (u : Fin n → V) (v : Fin m → V) :
    E (n+m) (CompletedTensorAppend.append V n m (pureHilbert V u) (pureHilbert V v)) =
      field μ J n m (pureHilbert V u) (pureHilbert V v) := by
  rw [CompletedTensorAppend.append_pure]
  apply Lp.ext
  have hm := TupleAppendMeasure.measurePreserving_split μ n m
  have ha := hm.quasiMeasurePreserving.ae_eq_comp
    ((Measure.quasiMeasurePreserving_fst (μ := M n) (ν := M m)).ae_eq_comp
      (realization_pure_ae μ J n u))
  have hb := hm.quasiMeasurePreserving.ae_eq_comp
    ((Measure.quasiMeasurePreserving_snd (μ := M n) (ν := M m)).ae_eq_comp
      (realization_pure_ae μ J m v))
  filter_upwards [realization_pure_ae μ J (n+m) (Fin.append u v),
    field_ae μ J n m (pureHilbert V u) (pureHilbert V v),ha,hb] with s hs hF ha hb
  simp only [Function.comp_apply,TupleAppendMeasure.split_apply] at ha hb
  rw [hs,hF,ha,hb,Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]

/-- Both completed tensor factors retain their exact original scalar sections. -/
theorem realization_append (n m : ℕ) (u : HilbertPower V n) (v : HilbertPower V m) :
    E (n+m) (CompletedTensorAppend.append V n m u v) = field μ J n m u v := by
  let B := CompletedTensorAppend.bilinear V n m
  let R := productBilinear μ n m
  have hpure (f : Fin n → V) (v : HilbertPower V m) :
      E (n+m) (CompletedTensorAppend.append V n m (pureHilbert V f) v) =
        field μ J n m (pureHilbert V f) v := by
    have he := continuousLinearMap_ext_pure V
      ((E (n+m)).toContinuousLinearMap.comp (B (pureHilbert V f)))
      ((pull μ n m).toContinuousLinearMap.comp
        ((R (E n (pureHilbert V f))).comp (E m).toContinuousLinearMap))
      (fun g ↦ field_pure μ J n m f g)
    exact congrArg (fun map ↦ map v) he
  have he := continuousLinearMap_ext_pure V
    ((E (n+m)).toContinuousLinearMap.comp (B.flip v))
    ((pull μ n m).toContinuousLinearMap.comp ((R.flip (E m v)).comp (E n).toContinuousLinearMap))
    (fun f ↦ hpure f v)
  exact congrArg (fun map ↦ map u) he

/-- Realizing the completed append multiplies the two actual scalar spatial sections. -/
theorem realization_append_ae (n m : ℕ) (u : HilbertPower V n) (v : HilbertPower V m) :
    E (n+m) (CompletedTensorAppend.append V n m u v) =ᵐ[M (n+m)] fun s ↦
      E n u (fun i ↦ s (i.castAdd m)) * E m v (fun j ↦ s (j.natAdd n)) := by
  rw [realization_append]
  exact field_ae μ J n m u v
end BCCK.ScalarTensorAppend
