module
public import BCCK.TupleAppendMeasure
public import BCCK.CompletedTensorAppend
public import BCCK.TemporalTensorRealization
/-! # Actual temporal sections of completed Hilbert tensor append

The genuine product L² tensor realization and original finite-tuple measure
split give the literal spatial append of temporal sections. Equality on actual
pure tapes extends continuously in both completed factors. Every degree,
including either empty factor, retains the same original finite time measures.
No separate realization, pointwise evaluation bound or Hilbert separability
premise is supplied.
-/
@[expose] public section
open MeasureTheory UniformSpace Set
open scoped TensorProduct ENNReal
noncomputable section
set_option maxHeartbeats 800000
namespace BCCK.TemporalTensorAppend
open PAM.OrderedWienerTensor
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
local notation "M" => PositiveTimePiL2Equivalence.realMeasure
local notation "E" => TemporalTensorRealization.equivalence H
local notation "T" => TemporalNoise.Space H

/-- Actual spatial tensor append of two original temporal L² sections. -/
def product (n m : ℕ) (u : Lp (HilbertPower H n) 2 (M n))
    (v : Lp (HilbertPower H m) 2 (M m)) : Lp (HilbertPower H (n+m)) 2 ((M n).prod (M m)) :=
  PAM.TensorCompletion.mapLp ((M n).prod (M m))
    (CompletedTensorAppend.equivalence H n m).toLinearIsometry
      (PAM.TensorLpProduct.row (M n) (M m) u v)

/-- The original product class retains the literal spatial append representative. -/
theorem product_ae (n m : ℕ) (u : Lp (HilbertPower H n) 2 (M n))
    (v : Lp (HilbertPower H m) 2 (M m)) : product H n m u v =ᵐ[(M n).prod (M m)]
      (fun q ↦ CompletedTensorAppend.append H n m (u q.1) (v q.2)) := by
  filter_upwards [PAM.TensorCompletion.mapLp_ae_eq ((M n).prod (M m))
    (CompletedTensorAppend.equivalence H n m).toLinearIsometry
      (PAM.TensorLpProduct.row (M n) (M m) u v),PAM.TensorLpProduct.row_ae_eq (M n) (M m) u v]
      with q hq hr
  exact hq.trans (congrArg (CompletedTensorAppend.equivalence H n m) hr)

/-- The original product measure gives the exact product of L² norms. -/
theorem norm_product (n m : ℕ) (u : Lp (HilbertPower H n) 2 (M n))
    (v : Lp (HilbertPower H m) 2 (M m)) : ‖product H n m u v‖ = ‖u‖ * ‖v‖ := by
  unfold product
  rw [LinearIsometry.norm_map,← PAM.TensorLpProduct.realize_tmul,LinearIsometry.norm_map,
    Completion.norm_coe,TensorProduct.norm_tmul]

/-- The genuine product field has its proved continuous bilinear structure. -/
def productBilinear (n m : ℕ) : Lp (HilbertPower H n) 2 (M n) →L[ℝ]
    Lp (HilbertPower H m) 2 (M m) →L[ℝ] Lp (HilbertPower H (n+m)) 2 ((M n).prod (M m)) :=
  (LinearMap.mk₂ ℝ (product H n m)
    (by intro u w v; simp only [product,PAM.TensorLpProduct.row_add_left,map_add])
    (by intro c u v; simp only [product,PAM.TensorLpProduct.row_smul_left,map_smul])
    (by intro u v w; simp only [product,PAM.TensorLpProduct.row_add_right,map_add])
    (by intro c u v; simp only [product,PAM.TensorLpProduct.row_smul_right,map_smul])).mkContinuous₂
      1 (fun u v ↦ by
        change ‖product H n m u v‖ ≤ 1 * ‖u‖ * ‖v‖
        rw [norm_product,one_mul])

/-- Reassociate the actual section product to the original combined time tuple. -/
def field (n m : ℕ) (u : HilbertPower T n) (v : HilbertPower T m) :
    Lp (HilbertPower H (n+m)) 2 (M (n+m)) :=
  Lp.compMeasurePreserving (TupleAppendMeasure.split n m)
    (TupleAppendMeasure.measurePreserving_split TemporalNoise.timeMeasure n m)
      (product H n m (E n u) (E m v))

/-- Reassociation preserves the literal Fin.castAdd/Fin.natAdd sections. -/
theorem field_ae (n m : ℕ) (u : HilbertPower T n) (v : HilbertPower T m) :
    field H n m u v =ᵐ[M (n+m)] (fun s ↦ CompletedTensorAppend.append H n m
      (E n u (fun i ↦ s (i.castAdd m))) (E m v (fun j ↦ s (j.natAdd n)))) := by
  have hm := TupleAppendMeasure.measurePreserving_split TemporalNoise.timeMeasure n m
  filter_upwards [Lp.coeFn_compMeasurePreserving (product H n m (E n u) (E m v)) hm,
    hm.quasiMeasurePreserving.ae_eq_comp (product_ae H n m (E n u) (E m v))] with s hs ht
  exact hs.trans (by simpa only [Function.comp_apply,TupleAppendMeasure.split_apply] using ht)

/-- Actual original-measure tuple pullback for these spatial tensor values. -/
def pull (n m : ℕ) : Lp (HilbertPower H (n+m)) 2 ((M n).prod (M m)) →ₗᵢ[ℝ]
    Lp (HilbertPower H (n+m)) 2 (M (n+m)) :=
  Lp.compMeasurePreservingₗᵢ ℝ (TupleAppendMeasure.split n m)
    (TupleAppendMeasure.measurePreserving_split TemporalNoise.timeMeasure n m)

/-- Literal pure temporal tapes concatenate to the actual pure spatial sections. -/
theorem field_pure (n m : ℕ) (u : Fin n → T) (v : Fin m → T) :
    E (n+m) (CompletedTensorAppend.append T n m (pureHilbert T u) (pureHilbert T v)) =
      field H n m (pureHilbert T u) (pureHilbert T v) := by
  rw [CompletedTensorAppend.append_pure]
  apply Lp.ext
  have hm := TupleAppendMeasure.measurePreserving_split TemporalNoise.timeMeasure n m
  have ha := hm.quasiMeasurePreserving.ae_eq_comp
    ((Measure.quasiMeasurePreserving_fst (μ := M n) (ν := M m)).ae_eq_comp
      (TemporalTensorRealization.equivalence_pure_ae H n u))
  have hb := hm.quasiMeasurePreserving.ae_eq_comp
    ((Measure.quasiMeasurePreserving_snd (μ := M n) (ν := M m)).ae_eq_comp
      (TemporalTensorRealization.equivalence_pure_ae H m v))
  filter_upwards [TemporalTensorRealization.equivalence_pure_ae H (n+m) (Fin.append u v),
    field_ae H n m (pureHilbert T u) (pureHilbert T v),ha,hb] with s hs hF ha hb
  simp only [Function.comp_apply,TupleAppendMeasure.split_apply] at ha hb
  rw [hs,hF,ha,hb,CompletedTensorAppend.append_pure]
  congr 1
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp

/-- Both actual completed factors retain exact append under temporal realization. -/
theorem equivalence_append (n m : ℕ) (u : HilbertPower T n) (v : HilbertPower T m) :
    E (n+m) (CompletedTensorAppend.append T n m u v) = field H n m u v := by
  let B := CompletedTensorAppend.bilinear T n m
  let R := productBilinear H n m
  have hpure (f : Fin n → T) (v : HilbertPower T m) :
      E (n+m) (CompletedTensorAppend.append T n m (pureHilbert T f) v) =
        field H n m (pureHilbert T f) v := by
    have he := continuousLinearMap_ext_pure T
      ((E (n+m)).toLinearIsometry.toContinuousLinearMap.comp (B (pureHilbert T f)))
      ((pull H n m).toContinuousLinearMap.comp
        ((R (E n (pureHilbert T f))).comp (E m).toLinearIsometry.toContinuousLinearMap))
      (fun g ↦ field_pure H n m f g)
    exact congrArg (fun F ↦ F v) he
  have he := continuousLinearMap_ext_pure T
    ((E (n+m)).toLinearIsometry.toContinuousLinearMap.comp (B.flip v))
    ((pull H n m).toContinuousLinearMap.comp
      ((R.flip (E m v)).comp (E n).toLinearIsometry.toContinuousLinearMap))
    (fun f ↦ hpure f v)
  exact congrArg (fun F ↦ F u) he

/-- Original combined-tuple sections of completed append are the actual fiber append. -/
theorem equivalence_append_ae (n m : ℕ) (u : HilbertPower T n) (v : HilbertPower T m) :
    E (n+m) (CompletedTensorAppend.append T n m u v) =ᵐ[M (n+m)]
      (fun s ↦ CompletedTensorAppend.append H n m
        (E n u (fun i ↦ s (i.castAdd m))) (E m v (fun j ↦ s (j.natAdd n)))) := by
  rw [equivalence_append]
  exact field_ae H n m u v

/-- In the original two-factor time measure the tuple is exactly Fin.append. -/
theorem append_sections (n m : ℕ) (u : HilbertPower T n) (v : HilbertPower T m) :
    ∀ᵐ q ∂(M n).prod (M m),
      E (n+m) (CompletedTensorAppend.append T n m u v) (Fin.append q.1 q.2) =
        CompletedTensorAppend.append H n m (E n u q.1) (E m v q.2) := by
  have hm := (TupleAppendMeasure.measurePreserving_split TemporalNoise.timeMeasure n m).symm
    (TupleAppendMeasure.split n m)
  have h := hm.quasiMeasurePreserving.ae_eq_comp (equivalence_append_ae H n m u v)
  filter_upwards [h] with q hq
  simpa only [Function.comp_apply,TupleAppendMeasure.split_symm,Fin.append_left,Fin.append_right]
    using hq
end BCCK.TemporalTensorAppend
