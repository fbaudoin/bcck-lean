module

public import BCCK.ContinuousHilbertNoise
public import BCCK.PredictableMartingale

/-! # Actual continuous versions of predictable box integrals -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.ContinuousPredictableBoxes
open PredictableLocalization ElementaryTemporalIntegral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- A literal constant Hilbert vector on a conventional predictable box. -/
def box (a b : ℝ≥0) (S : Set (IsonormalConstruction.Sample ι))
    (hS : MeasurableSet[TemporalNoise.filtration basis (a : ℝ)] S) (v : H) :
    PredictableSigma.Space basis :=
  indicatorConstLp 2 (PredictableSigma.measurableSet_box basis a b S hS)
    (PredictableSigma.measure_box_ne_top basis a b S hS) v

omit [CompleteSpace H] in
/-- Original horizon restriction is the literal truncated box, including empty boxes. -/
theorem before_box (a b t : ℝ≥0) (S : Set (IsonormalConstruction.Sample ι))
    (hS : MeasurableSet[TemporalNoise.filtration basis (a : ℝ)] S) (v : H) :
    before basis t (box basis a b S hS v) = box basis a (min b t) S hS v := by
  let : MeasurableSpace (ℝ≥0 × IsonormalConstruction.Sample ι) := PredictableSigma.sigma basis
  change L2Indicator.contraction _ _ (indicatorConstLp 2 _ _ v) = _
  rw [L2Indicator.contraction_indicatorConst]
  apply GeneratedL2Density.indicator_congr_set
  ext p
  simp only [mem_inter_iff, mem_compl_iff, mem_prod, mem_Ioi, mem_univ, and_true,
    mem_Ioc, le_min_iff, not_lt]
  tauto

omit [CompleteSpace H] in
/-- A box whose temporal interval is empty is the actual zero L² class. -/
theorem box_zero (a b : ℝ≥0) (hba : b ≤ a) (S : Set (IsonormalConstruction.Sample ι))
    (hS : MeasurableSet[TemporalNoise.filtration basis (a : ℝ)] S) (v : H) :
    box basis a b S hS v = 0 := by
  let : MeasurableSpace (ℝ≥0 × IsonormalConstruction.Sample ι) := PredictableSigma.sigma basis
  change indicatorConstLp 2 _ _ v = 0
  have he : Ioc a b ×ˢ S = ∅ := by rw [Ioc_eq_empty_of_le hba, empty_prod]
  rw [GeneratedL2Density.indicator_congr_set he _ MeasurableSet.empty _ (by simp) v]
  simp

/-- Exact integral of an ordered box is its originally constructed elementary increment. -/
theorem integral_box_ae (a b : ℝ≥0) (hab : a ≤ b)
    (S : Set (IsonormalConstruction.Sample ι))
    (hS : MeasurableSet[TemporalNoise.filtration basis (a : ℝ)] S) (v : H) :
    (PredictableIntegral.integral basis (box basis a b S hS v) : IsonormalConstruction.Sample ι → ℝ)
      =ᵐ[IsonormalConstruction.law ι]
        (fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) ω * increment basis a b v ω) := by
  change (PredictableRowIntegral.integral basis (PredictableIntegral.intoCompleted basis
    (box basis a b S hS v)) : IsonormalConstruction.Sample ι → ℝ) =ᵐ[_] _
  rw [show box basis a b S hS v = indicatorConstLp 2
    (PredictableSigma.measurableSet_box basis a b S hS)
    (PredictableSigma.measure_box_ne_top basis a b S hS) v from rfl,
    intoCompleted_box basis a b hab S hS v, FutureIntegralOrthogonality.integral_row]
  exact integralMap_ae basis a b v (PredictableSigma.eventCoefficient basis a S hS)

/-- The literal continuous direction-increment formula for a predictable box. -/
def process (a b : ℝ≥0) (S : Set (IsonormalConstruction.Sample ι)) (v : H) :
    ℝ≥0 → IsonormalConstruction.Sample ι → ℝ :=
  fun t ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) ω *
    (ContinuousHilbertNoise.version basis v (min b t) ω -
      ContinuousHilbertNoise.version basis v (min a t) ω)

/-- Every sample path is continuous; no coefficient bound is used in this step. -/
theorem continuous_process (a b : ℝ≥0) (S : Set (IsonormalConstruction.Sample ι))
    (v : H) (ω : IsonormalConstruction.Sample ι) :
    Continuous (fun t ↦ process basis a b S v t ω) :=
  continuous_const.mul
    (((ContinuousHilbertNoise.continuous_version basis v ω).comp
      (continuous_const.min continuous_id)).sub
      ((ContinuousHilbertNoise.continuous_version basis v ω).comp
        (continuous_const.min continuous_id)))

/-- Exact fixed-time agreement with the actual horizon integral. -/
theorem process_ae (a b : ℝ≥0) (hab : a ≤ b)
    (S : Set (IsonormalConstruction.Sample ι))
    (hS : MeasurableSet[TemporalNoise.filtration basis (a : ℝ)] S) (v : H) (t : ℝ≥0) :
    process basis a b S v t =ᵐ[IsonormalConstruction.law ι]
      PredictableMartingale.value basis (box basis a b S hS v) t := by
  change _ =ᵐ[_] PredictableIntegral.integral basis (before basis t (box basis a b S hS v))
  rw [before_box]
  by_cases hat : a ≤ t
  · have ham : a ≤ min b t := le_min hab hat
    refine Filter.EventuallyEq.trans ?_ (integral_box_ae basis a (min b t) ham S hS v).symm
    filter_upwards [ContinuousHilbertNoise.version_sub_ae basis a (min b t) ham v] with ω hω
    simpa only [process, min_eq_left hat] using congrArg
      (fun z ↦ S.indicator (fun _ ↦ (1 : ℝ)) ω * z) hω
  · have hta : t ≤ a := le_of_lt (lt_of_not_ge hat)
    rw [box_zero basis a (min b t) ((min_le_right b t).trans hta) S hS v, map_zero]
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := IsonormalConstruction.law ι)] with ω hω
    simp only [process, min_eq_right hta, min_eq_right (hta.trans hab), sub_self, mul_zero]
    exact hω.symm

/-- Fixed-time sections of the continuous box process are measurable. -/
theorem measurable_process_section (a b : ℝ≥0)
    (S : Set (IsonormalConstruction.Sample ι))
    (hS : MeasurableSet[TemporalNoise.filtration basis (a : ℝ)] S) (v : H) (t : ℝ≥0) :
    Measurable (process basis a b S v t) :=
  (measurable_const.indicator ((TemporalNoise.filtration basis).le (a : ℝ) S hS)).mul
    ((ContinuousHilbertNoise.measurable_version basis v _).sub
      (ContinuousHilbertNoise.measurable_version basis v _))

/-- The actual continuous box process is jointly measurable. -/
theorem measurable_process (a b : ℝ≥0)
    (S : Set (IsonormalConstruction.Sample ι))
    (hS : MeasurableSet[TemporalNoise.filtration basis (a : ℝ)] S) (v : H) :
    Measurable (Function.uncurry (process basis a b S v)) :=
  measurable_uncurry_of_continuous_of_measurable (continuous_process basis a b S v)
    (measurable_process_section basis a b S hS v)

/-- The original null augmentation retains genuine adaptation of the continuous process. -/
theorem measurable_process_past (a b : ℝ≥0) (hab : a ≤ b)
    (S : Set (IsonormalConstruction.Sample ι))
    (hS : MeasurableSet[TemporalNoise.filtration basis (a : ℝ)] S) (v : H) (t : ℝ≥0) :
    Measurable[TemporalNoise.filtration basis (t : ℝ)] (process basis a b S v t) :=
  CompletedPastMeasurability.measurable_of_ae_eq basis (t : ℝ)
    (PredictableMartingale.measurable_value basis (box basis a b S hS v) t)
    (process_ae basis a b hab S hS v t)

/-- The actual continuous version is a martingale in the same original filtration. -/
theorem martingale_process (a b : ℝ≥0) (hab : a ≤ b)
    (S : Set (IsonormalConstruction.Sample ι))
    (hS : MeasurableSet[TemporalNoise.filtration basis (a : ℝ)] S) (v : H) :
    Martingale (process basis a b S v) (PredictableSigma.filtration basis)
      (IsonormalConstruction.law ι) :=
  (PredictableMartingale.martingale basis (box basis a b S hS v)).congr
    (fun t ↦ (measurable_process_past basis a b hab S hS v t).stronglyMeasurable)
    (fun t ↦ (process_ae basis a b hab S hS v t).symm)

end BCCK.ContinuousPredictableBoxes
