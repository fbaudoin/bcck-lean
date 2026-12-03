module
public import BCCK.ChainSplitCoordinates
public import BCCK.OrderedHeatAbsolute
public import BCCK.ColoredEndpointBlock
public import BCCK.ColoredSplitCut
public import BCCK.FundamentalWhiteJoint
/-! # Exact raw spatial integration for the original colored cut tests

The literal late and early ordered heat chains have a jointly measurable
shared-point product. Actual Chapman--Kolmogorov gives its signed spatial
integral. Positive-time heat nonnegativity and the exact absolute-coupling
identity give the matching absolute integral, for arbitrary signed coupling.
The strict-lag raw test is shown equal to this literal product, including both
zero degrees and all boundary-time tuples.
-/

@[expose] public section
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
namespace BCCK.ColoredBlockRawIntegral
variable {X : Type*} [MeasurableSpace X] (p : ℝ → X → X → ℝ) (β : ℝ)

local notation "Tape" => (fun n : ℕ ↦ (Fin n → ℝ) × (Fin n → X))

/-- The literal late chain times the early chain at the common spatial point. -/
def raw (n m : ℕ) (a T : ℝ) (x y : X) (q : X × Tape (n+m)) : ℝ :=
  FundamentalKernel.ordered p β (T-a) x q.1
    (ChainSplitCoordinates.late a (fun i ↦ (q.2.1 i,q.2.2 i))) *
  FundamentalKernel.ordered p β a q.1 y
    (ChainSplitCoordinates.early (fun i ↦ (q.2.1 i,q.2.2 i)))

/-- Joint measurability retains every actual original spatial/time coordinate. -/
theorem measurable_raw (hp : Measurable (fun q : ℝ × X × X ↦ p q.1 q.2.1 q.2.2))
    (n m : ℕ) (a T : ℝ) (x y : X) : Measurable (raw p β n m a T x y) := by
  have hl : Measurable (fun q : X × Tape (n+m) ↦
      ((T-a,(x,q.1)), ChainSplitCoordinates.late a (fun i ↦ (q.2.1 i,q.2.2 i)))) := by
    apply Measurable.prodMk
    · fun_prop
    · apply Measurable.of_eval
      intro j
      unfold ChainSplitCoordinates.late
      fun_prop
  have he : Measurable (fun q : X × Tape (n+m) ↦
      ((a,(q.1,y)), ChainSplitCoordinates.early (fun i ↦ (q.2.1 i,q.2.2 i)))) := by
    apply Measurable.prodMk
    · fun_prop
    · apply Measurable.of_eval
      intro i
      unfold ChainSplitCoordinates.early
      fun_prop
  exact ((FundamentalWhiteJoint.measurable_ordered p β hp m).comp hl).mul
    ((FundamentalWhiteJoint.measurable_ordered p β hp n).comp he)

variable (μ : Measure X)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s+t) x y)

include hCK in
/-- Literal Chapman--Kolmogorov integrates the raw block to the prescribed cut coefficient. -/
theorem integral_raw (n m : ℕ) (a T : ℝ) (ha : 0 < a) (haT : a < T)
    (x y : X) (q : Tape (n+m)) :
    Integrable (fun z ↦ raw p β n m a T x y (z,q)) μ ∧
      (∫ z, raw p β n m a T x y (z,q) ∂μ) =
        ChainSplitPartition.windowedOrdered p β a T x y
          (⟨n,by omega⟩ : Fin (n+m+1)) (fun i ↦ (q.1 i,q.2 i)) :=
  ChainSplitCoordinates.integral_windowed μ p hCK β a T ha haT x y
    (fun i ↦ (q.1 i,q.2 i))

include hCK in
/-- The absolute integral is exact, even for a negative original coupling. -/
theorem integral_abs_raw (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
    (n m : ℕ) (a T : ℝ) (ha : 0 < a) (haT : a < T)
    (x y : X) (q : Tape (n+m)) :
    (∫ z, |raw p β n m a T x y (z,q)| ∂μ) =
      |ChainSplitPartition.windowedOrdered p β a T x y
        (⟨n,by omega⟩ : Fin (n+m+1)) (fun i ↦ (q.1 i,q.2 i))| := by
  have habs (z : X) : |raw p β n m a T x y (z,q)| =
      raw p |β| n m a T x y (z,q) := by
    unfold raw
    rw [abs_mul, OrderedHeatAbsolute.abs_ordered p hn β m (T-a) (sub_pos.mpr haT),
      OrderedHeatAbsolute.abs_ordered p hn β n a ha]
  simp_rw [habs]
  rw [(integral_raw p |β| μ hCK n m a T ha haT x y q).2]
  classical
  unfold ChainSplitPartition.windowedOrdered
  split_ifs with hw
  · exact (OrderedHeatAbsolute.abs_ordered p hn β (n+m) T (ha.trans haT) x y _).symm
  · exact (abs_zero).symm
omit [MeasurableSpace X] in
/-- Chronology itself removes the extra strict-lag cutoff, including its boundary. -/
theorem shift_raw_ordered (m : ℕ) (a S : ℝ) (x z : X)
    (t : Fin m → ℝ) (v : Fin m → X) :
    CovarianceTemporalShift.raw a m (FundamentalColoredTensor.raw p β m S x z) (t,v) =
      FundamentalKernel.ordered p β S x z (fun j ↦ (t j-a,v j)) := by
  classical
  unfold CovarianceTemporalShift.raw
  by_cases ht : t ∈ TemporalTupleShift.window a m
  · rw [indicator_of_mem ht]
    exact (FundamentalKernel.ordered_eq_chain p β z m S x
      (fun j ↦ (t j-a,v j))).symm
  · rw [indicator_of_notMem ht]
    symm
    apply ite_eq_right
    intro hc
    apply ht
    intro j
    exact sub_pos.mp (hc.2 j).1

section Source
variable [SigmaFinite μ] (heat : SourceHeatKernelProperties.Properties μ p)
  (γ r C : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hC : 0 ≤ C)
  (hD : 0 < 1+2*γ-r) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))

/-- The actual full admissible source block test has exactly this raw heat product. -/
theorem blockTest_apply (n m : ℕ) (a T : ℝ) (ha : 0 < a) (haT : a < T)
    (x y z : X) (q : Tape (n+m)) :
    (ColoredEndpointBlock.blockTest μ p heat β γ r C hγ h2γr hC hD hu
      n m a T ha haT x y z : Tape (n+m) → ℝ) q = raw p β n m a T x y (z,q) := by
  change CovarianceTemporalAppend.raw (FundamentalColoredTensor.raw p β n a z y)
    (CovarianceTemporalShift.raw a m (FundamentalColoredTensor.raw p β m (T-a) x z)) q = _
  unfold CovarianceTemporalAppend.raw
  rw [shift_raw_ordered]
  have he : FundamentalColoredTensor.raw p β n a z y
      ((TupleAppendMeasure.split n m q.1).1,(TupleAppendMeasure.split n m q.2).1) =
        FundamentalKernel.ordered p β a z y
          (fun i : Fin n ↦ (q.1 (i.castAdd m),q.2 (i.castAdd m))) := by
    simpa only [FundamentalColoredTensor.raw, ColoredHeatChainMeasure.separatedChain,
      TupleAppendMeasure.split_apply] using
      (FundamentalKernel.ordered_eq_chain p β y n a z
        (fun i : Fin n ↦ (q.1 (i.castAdd m),q.2 (i.castAdd m)))).symm
  rw [he]
  unfold raw
  simp only [TupleAppendMeasure.split_apply]
  exact mul_comm _ _
end Source
end BCCK.ColoredBlockRawIntegral
