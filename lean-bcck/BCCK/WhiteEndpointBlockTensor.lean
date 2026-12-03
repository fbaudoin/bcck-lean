module
public import BCCK.WhiteScalarTupleShift
public import BCCK.ScalarTensorAppend
public import BCCK.FundamentalWhiteJoint
public import BCCK.ChainSplitCoordinates
public import BCCK.AppendSymmetry

/-! # Literal original ordered white endpoint tensors on split time intervals -/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BCCK.WhiteEndpointBlockTensor
open PAM.OrderedWienerTensor

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (heat : SourceHeatKernelProperties.Properties μ p)
  (β r C : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
local notation "V" => WhiteNoiseSpace.Space μ
local notation "M" => WhiteHeatChainMeasure.tuple μ
local notation "BaseMeasure" => WhiteHeatChainMeasure.base μ
local notation "W" => WhiteHeatTensor.equivalence μ
local notation "O" => FundamentalWhiteTensor.orderedTensor μ p β heat r C hr hr1 hC hu
local notation "K" => FundamentalWhiteTensor.kernel μ p β heat r C hr hr1 hC hu
local notation "J" => TemporalExtension.shift (H := Lp ℝ 2 μ)
local notation "R" => FundamentalKernel.ordered p β

/-- Literal concatenation of the earlier ordered tensor and the actual later shifted one. -/
def block (n m : ℕ) (a T : ℝ) (ha : 0 < a) (haT : a < T) (x y z : X) : HilbertPower V (n+m) :=
  CompletedTensorAppend.append V n m (O n a ha z y)
    (HilbertTensorTransport.completedMap (J a ha.le) m (O m (T-a) (sub_pos.mpr haT) x z))

include heat in
omit [SigmaFinite μ] in
/-- Every original raw ordered endpoint section is measurable on its actual time-space tuple. -/
theorem measurable_ordered (n : ℕ) (T : ℝ) (x y : X) :
    Measurable (R T x y : (Fin n → ℝ × X) → ℝ) :=
  (FundamentalWhiteJoint.measurable_ordered p β heat.measurable n).comp
    (show Measurable (fun q : Fin n → ℝ × X ↦ ((T,(x,y)),q)) from
      measurable_const.prodMk measurable_id)

/-- The original ordered tensor retains its actual chronological coefficient. -/
theorem ordered_ae (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    W n (O n T hT x y) =ᵐ[M n] R T x y :=
  WhiteHeatTensor.ofMemLp_ae μ n _ (FundamentalWhiteTensor.memLp_ordered μ p β heat
    r C hr hr1 hC hu n T hT x y)

/-- The shifted later tape's cutoff is already enforced by its own strict chronology. -/
theorem shifted_ordered_ae (m : ℕ) (a T : ℝ) (ha : 0 < a) (hT : 0 < T) (x z : X) :
    W m (HilbertTensorTransport.completedMap (J a ha.le) m (O m T hT x z)) =ᵐ[M m]
      (fun w ↦ R T x z (fun i ↦ ((w i).1-a,(w i).2))) := by
  refine (WhiteScalarTupleShift.shifted_ae μ a ha.le m (O m T hT x z) _
    (measurable_ordered μ p heat β m T x z)
    (ordered_ae μ p heat β r C hr hr1 hC hu m T hT x z)).trans ?_
  apply ae_of_all
  intro w
  by_cases h : ∀ i, a < (w i).1
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h]
    symm
    classical
    unfold FundamentalKernel.ordered
    apply ite_eq_right
    intro hc
    apply h
    exact fun i ↦ sub_pos.mp (hc.2 i).1

/-- The completed block realizes exactly the two literal endpoint coefficients at their common point. -/
theorem block_ae (n m : ℕ) (a T : ℝ) (ha : 0 < a) (haT : a < T) (x y z : X) :
    W (n+m) (block μ p heat β r C hr hr1 hC hu n m a T ha haT x y z) =ᵐ[M (n+m)]
      (fun w ↦ R (T-a) x z (ChainSplitCoordinates.late a w) * R a z y (ChainSplitCoordinates.early w)) := by
  let u := O n a ha z y
  let v := HilbertTensorTransport.completedMap (J a ha.le) m (O m (T-a) (sub_pos.mpr haT) x z)
  have h := ScalarTensorAppend.realization_append_ae BaseMeasure (WhiteProductNoise.equivalence μ).toLinearIsometry n m u v
  have hm := TupleAppendMeasure.measurePreserving_split BaseMeasure n m
  have hE := hm.quasiMeasurePreserving.ae_eq_comp
    ((Measure.quasiMeasurePreserving_fst (μ := M n) (ν := M m)).ae_eq_comp
      (ordered_ae μ p heat β r C hr hr1 hC hu n a ha z y))
  have hL := hm.quasiMeasurePreserving.ae_eq_comp
    ((Measure.quasiMeasurePreserving_snd (μ := M n) (ν := M m)).ae_eq_comp
      (shifted_ordered_ae μ p heat β r C hr hr1 hC hu m a (T-a) ha (sub_pos.mpr haT) x z))
  filter_upwards [h,hE,hL] with w hw hE hL
  simp only [Function.comp_apply,TupleAppendMeasure.split_apply] at hE hL
  change W (n+m) (CompletedTensorAppend.append V n m u v) w = _ at hw
  change W (n+m) (CompletedTensorAppend.append V n m u v) w = _
  refine hw.trans ?_
  change (W n u (fun i ↦ w (i.castAdd m))) * (W m v (fun j ↦ w (j.natAdd n))) = _
  dsimp only [u,v]
  rw [hE,hL]
  exact mul_comm _ _

/-- The full projection of the two symmetric blocks equals that of the two ordered blocks. -/
theorem projection_sym (n m : ℕ) (a T : ℝ) (ha : 0 < a) (haT : a < T) (x y z : X) :
    HilbertSymmetrization.projection V (n+m) (CompletedTensorAppend.append V n m
      (K n a ha z y).val (HilbertTensorTransport.symmetricMap (J a ha.le) m
        (K m (T-a) (sub_pos.mpr haT) x z)).val) =
      HilbertSymmetrization.projection V (n+m) (block μ p heat β r C hr hr1 hC hu n m a T ha haT x y z) := by
  change HilbertSymmetrization.projection V (n+m) (CompletedTensorAppend.append V n m
    (average V n (O n a ha z y))
    (HilbertTensorTransport.completedMap (J a ha.le) m (average V m (O m (T-a) (sub_pos.mpr haT) x z)))) = _
  rw [HilbertTensorTransport.completedMap_average]
  exact AppendSymmetry.projection_append V n m _ _
end BCCK.WhiteEndpointBlockTensor
