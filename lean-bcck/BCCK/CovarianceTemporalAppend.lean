module
public import BCCK.CovarianceTemporalTests
public import BCCK.FiniteCovarianceTestAppend
public import BCCK.TemporalTensorAppend

/-! # Literal block products of original finite absolute-covariance joint tests

Both temporal and spatial coordinates use the actual prefix/suffix product measures.
The extended-valued absolute energy factors exactly; hence arbitrary full finite-energy
joint tests can be multiplied in independent blocks. The existing represented vectors
append in the original temporal tensor space. Applying this to shifted tests gives
shifted blocks without any additional admissibility or realization hypothesis.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.CovarianceTemporalAppend
open PAM.OrderedWienerTensor
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
local notation "M" => PositiveTimePiL2Equivalence.realMeasure
local notation "P" => FiniteProductL2Tensor.tupleMeasure μ
local notation "Kn" => FiniteFactorKernel.kernel (K := K)
local notation "hKn" => FiniteFactorKernel.measurable_kernel hK

/-- Multiply the two raw tests on their literal time and space prefix/suffix blocks. -/
def raw {n m : ℕ} (f : (Fin n → ℝ) × (Fin n → X) → ℝ)
    (g : (Fin m → ℝ) × (Fin m → X) → ℝ)
    (q : (Fin (n+m) → ℝ) × (Fin (n+m) → X)) : ℝ :=
  f ((TupleAppendMeasure.split n m q.1).1,(TupleAppendMeasure.split n m q.2).1) *
    g ((TupleAppendMeasure.split n m q.1).2,(TupleAppendMeasure.split n m q.2).2)

/-- Actual joint measurability of the block product. -/
theorem measurable_raw {n m : ℕ}
    {f : (Fin n → ℝ) × (Fin n → X) → ℝ} {g : (Fin m → ℝ) × (Fin m → X) → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (raw f g) :=
  (hf.comp (((TupleAppendMeasure.split n m).measurable.comp measurable_fst).fst.prodMk
    ((TupleAppendMeasure.split n m).measurable.comp measurable_snd).fst)).mul
    (hg.comp (((TupleAppendMeasure.split n m).measurable.comp measurable_fst).snd.prodMk
      ((TupleAppendMeasure.split n m).measurable.comp measurable_snd).snd))

include hK in
/-- Exact original integrated absolute energy factorization, including infinite energies. -/
theorem energy_raw {n m : ℕ}
    {f : (Fin n → ℝ) × (Fin n → X) → ℝ} {g : (Fin m → ℝ) × (Fin m → X) → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    AdmissibleJointFields.energy (M (n+m)) (P (n+m)) (K := Kn (n+m)) (raw f g) =
      AdmissibleJointFields.energy (M n) (P n) (K := Kn n) f *
        AdmissibleJointFields.energy (M m) (P m) (K := Kn m) g := by
  unfold AdmissibleJointFields.energy
  have he (t : Fin (n+m) → ℝ) : AdmissibleTests.energy (P (n+m)) (Kn (n+m))
      (fun x ↦ raw f g (t,x)) =
      AdmissibleTests.energy (P n) (Kn n)
        (fun x ↦ f ((TupleAppendMeasure.split n m t).1,x)) *
      AdmissibleTests.energy (P m) (Kn m)
        (fun x ↦ g ((TupleAppendMeasure.split n m t).2,x)) :=
    FiniteCovarianceTestAppend.energy_raw μ hK
      (fun x ↦ f ((TupleAppendMeasure.split n m t).1,x))
      (fun x ↦ g ((TupleAppendMeasure.split n m t).2,x))
      (hf.comp (measurable_const.prodMk measurable_id))
      (hg.comp (measurable_const.prodMk measurable_id))
  simp_rw [he]
  have hEF := JointCovarianceEnergy.measurable_section_energy (P n) (hKn n) hf
  have hEG := JointCovarianceEnergy.measurable_section_energy (P m) (hKn m) hg
  exact ((TupleAppendMeasure.measurePreserving_split TemporalNoise.timeMeasure n m).lintegral_comp
    ((hEF.comp measurable_fst).mul (hEG.comp measurable_snd))).trans
      (lintegral_prod_mul hEF.aemeasurable hEG.aemeasurable)

/-- Any two full joint finite-energy tests give a full joint finite-energy block product. -/
def test (n m : ℕ) (f : CovarianceTemporalTests.TestSpace μ hK n)
    (g : CovarianceTemporalTests.TestSpace μ hK m) : CovarianceTemporalTests.TestSpace μ hK (n+m) :=
  ⟨raw f g,measurable_raw f.property.1 g.property.1,by
    rw [energy_raw μ hK f.property.1 g.property.1]
    exact ENNReal.mul_lt_top f.property.2 g.property.2⟩

variable (S : ℕ → Set X) (hS : ∀ k, MeasurableSet (S k))
  (hadmS : ∀ k, AdmissibleTests.Admissible μ K ((S k).indicator (fun _ ↦ (1 : ℝ))))
  (hcover : ∀ x, ∀ᶠ k in Filter.atTop, x ∈ S k)
local notation "Base" => SobolevCompletion.Hilbert (AdmissiblePotential.transform μ hK)
local notation "G" => TemporalTensorRealization.equivalence Base
local notation "V" => CovarianceTemporalTests.vector μ hK S hS hadmS hcover
local notation "O" => FiniteCovarianceTensor.ofTest μ hK S hS hadmS hcover

/-- The block product represents the completed append of the two actual temporal vectors. -/
theorem vector_test (n m : ℕ) (f : CovarianceTemporalTests.TestSpace μ hK n)
    (g : CovarianceTemporalTests.TestSpace μ hK m) :
    V (n+m) (test μ hK n m f g) =
      CompletedTensorAppend.append (TemporalNoise.Space Base) n m (V n f) (V m g) := by
  apply (G (n+m)).injective
  apply Lp.ext
  have hm := TupleAppendMeasure.measurePreserving_split TemporalNoise.timeMeasure n m
  have hf := hm.quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_fst (μ := M n) (ν := M m)).ae
      (CovarianceTemporalTests.temporal_sections μ hK S hS hadmS hcover n f))
  have hg := hm.quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_snd (μ := M n) (ν := M m)).ae
      (CovarianceTemporalTests.temporal_sections μ hK S hS hadmS hcover m g))
  filter_upwards [hf,hg,CovarianceTemporalTests.temporal_sections μ hK S hS hadmS hcover
    (n+m) (test μ hK n m f g),TemporalTensorAppend.equivalence_append_ae Base n m (V n f) (V m g)]
      with t hf hg hnew ht
  simp only [TupleAppendMeasure.split_apply] at hf hg
  obtain ⟨hfa,hefa⟩ := hf
  obtain ⟨hga,hega⟩ := hg
  obtain ⟨hna,hena⟩ := hnew
  rw [hena,ht,hefa,hega]
  let F : AdmissibleTests.space (P n) (hKn n) :=
    ⟨fun x ↦ (f : (Fin n → ℝ) × (Fin n → X) → ℝ) ((fun i ↦ t (i.castAdd m)),x),hfa⟩
  let Q : AdmissibleTests.space (P m) (hKn m) :=
    ⟨fun x ↦ (g : (Fin m → ℝ) × (Fin m → X) → ℝ) ((fun j ↦ t (j.natAdd n)),x),hga⟩
  have heq : (⟨fun x ↦ (test μ hK n m f g :
      (Fin (n+m) → ℝ) × (Fin (n+m) → X) → ℝ) (t,x),hna⟩ :
        AdmissibleTests.space (P (n+m)) (hKn (n+m))) =
          FiniteCovarianceTestAppend.test μ hK n m F Q := by
    apply Subtype.ext
    funext x
    simp only [test,raw,FiniteCovarianceTestAppend.test,FiniteCovarianceTestAppend.raw,
      TupleAppendMeasure.split_apply,F,Q]
  exact (congrArg (O (n+m)) heq).trans
    (FiniteCovarianceTestAppend.ofTest_append μ hK S hS hadmS hcover n m F Q)
end BCCK.CovarianceTemporalAppend
