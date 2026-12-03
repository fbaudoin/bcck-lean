module
public import BCCK.CovarianceTemporalTests
public import BCCK.L2Indicator

/-! # Genuine temporal restriction of full original covariance joint tests

A measurable event in the original finite time tuple can mask any full finite-absolute-
covariance joint test. Its absolute energy decreases, and the represented original
vector is the actual L² temporal indicator of its previous realization. This yields
norm contraction, without bounded covariance or pointwise-admissibility assumptions.
Actual temporal-a.e. raw equality also gives equality of the represented vectors.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.CovarianceTemporalMask
open PAM.OrderedWienerTensor
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ
local notation "Kn" => FiniteFactorKernel.kernel (K := K)

/-- Literal temporal indicator of the original raw joint test. -/
def raw {n : ℕ} (A : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) × (Fin n → X) → ℝ) (q : (Fin n → ℝ) × (Fin n → X)) : ℝ := by
  classical
  exact A.indicator (fun t ↦ f (t,q.2)) q.1

/-- Actual joint measurability after the measurable temporal restriction. -/
theorem measurable_raw {n : ℕ} {A : Set (Fin n → ℝ)} (hA : MeasurableSet A)
    {f : (Fin n → ℝ) × (Fin n → X) → ℝ} (hf : Measurable f) :
    Measurable (raw A f) := by
  have he : raw A f = (Prod.fst ⁻¹' A).indicator f := by
    classical
    funext q
    by_cases hq : q.1 ∈ A <;> simp [raw,hq]
  rw [he]
  exact hf.indicator (hA.preimage measurable_fst)

omit [SigmaFinite μ] in
/-- Genuine extended-valued absolute energy is monotone under temporal restriction. -/
theorem energy_raw_le {n : ℕ} (A : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) × (Fin n → X) → ℝ) :
    AdmissibleJointFields.energy (TM n) (PX n) (K := Kn n) (raw A f) ≤
      AdmissibleJointFields.energy (TM n) (PX n) (K := Kn n) f := by
  apply lintegral_mono
  intro t
  apply AdmissibleTests.energy_mono
  intro x
  classical
  by_cases ht : t ∈ A <;> simp [raw,ht,abs_nonneg]

/-- The restricted raw function stays in the same full finite-energy joint test class. -/
def test {n : ℕ} (A : Set (Fin n → ℝ)) (hA : MeasurableSet A)
    (f : CovarianceTemporalTests.TestSpace μ hK n) : CovarianceTemporalTests.TestSpace μ hK n :=
  ⟨raw A f,measurable_raw hA f.property.1,
    (energy_raw_le (K := K) μ A f).trans_lt f.property.2⟩

variable (S : ℕ → Set X) (hS : ∀ k, MeasurableSet (S k))
  (hadmS : ∀ k, AdmissibleTests.Admissible μ K ((S k).indicator (fun _ ↦ (1 : ℝ))))
  (hcover : ∀ x, ∀ᶠ k in atTop, x ∈ S k)
local notation "Base" => SobolevCompletion.Hilbert (AdmissiblePotential.transform μ hK)
local notation "G" => TemporalTensorRealization.equivalence Base
local notation "V" => CovarianceTemporalTests.vector μ hK S hS hadmS hcover
local notation "O" => FiniteCovarianceTensor.ofTest μ hK S hS hadmS hcover
local notation "hKn" => FiniteFactorKernel.measurable_kernel hK

/-- Raw equality outside an original temporal null set identifies the actual vectors. -/
theorem vector_congr_ae {n : ℕ} (f g : CovarianceTemporalTests.TestSpace μ hK n)
    (hfg : ∀ᵐ t ∂TM n, ∀ x,
      (f : (Fin n → ℝ) × (Fin n → X) → ℝ) (t,x) =
        (g : (Fin n → ℝ) × (Fin n → X) → ℝ) (t,x)) : V n f = V n g := by
  apply (G n).injective
  apply Lp.ext
  filter_upwards [hfg,CovarianceTemporalTests.temporal_sections μ hK S hS hadmS hcover n f,
    CovarianceTemporalTests.temporal_sections μ hK S hS hadmS hcover n g] with t hfg hf hg
  obtain ⟨hf,hef⟩ := hf
  obtain ⟨hg,heg⟩ := hg
  rw [hef,heg]
  apply congrArg (O n)
  exact Subtype.ext (funext hfg)

/-- The actual signed-potential realization identifies the zero test without an onto premise. -/
private theorem ofTest_zero (n : ℕ) :
    O n (0 : AdmissibleTests.space (PX n) (hKn n)) = 0 := by
  let F := FiniteCovarianceTensor.physical μ hK n
  apply F.injective
  have h := FiniteCovarianceTensor.physical_ofTest μ hK S hS hadmS hcover n
    (0 : AdmissibleTests.space (PX n) (hKn n))
  exact h.trans ((AdmissiblePotential.transform (PX n) (hKn n)).map_zero.trans F.map_zero.symm)

/-- Temporal masking is the genuine indicator on the original tensor-valued L² realization. -/
theorem vector_test {n : ℕ} (A : Set (Fin n → ℝ)) (hA : MeasurableSet A)
    (f : CovarianceTemporalTests.TestSpace μ hK n) :
    G n (V n (test μ hK A hA f)) = L2Indicator.contraction A hA (G n (V n f)) := by
  apply Lp.ext
  filter_upwards [CovarianceTemporalTests.temporal_sections μ hK S hS hadmS hcover n f,
    CovarianceTemporalTests.temporal_sections μ hK S hS hadmS hcover n (test μ hK A hA f),
    L2Indicator.contraction_ae A hA (G n (V n f))] with t hf hm hc
  obtain ⟨hf,hef⟩ := hf
  obtain ⟨hm,hem⟩ := hm
  rw [hem,hc]
  by_cases ht : t ∈ A
  · rw [indicator_of_mem ht,hef]
    apply congrArg (O n)
    apply Subtype.ext
    funext x
    change raw A f (t,x) = (f : (Fin n → ℝ) × (Fin n → X) → ℝ) (t,x)
    exact indicator_of_mem ht _
  · rw [indicator_of_notMem ht]
    have hz : (⟨fun x ↦ (test μ hK A hA f :
        (Fin n → ℝ) × (Fin n → X) → ℝ) (t,x),hm⟩ :
        AdmissibleTests.space (PX n) (hKn n)) = 0 := by
      apply Subtype.ext
      funext x
      change raw A f (t,x) = 0
      exact indicator_of_notMem ht _
    rw [hz]
    exact ofTest_zero μ hK S hS hadmS hcover n

/-- Restricting time decreases the actual original covariance-completion tensor norm. -/
theorem norm_vector_test_le {n : ℕ} (A : Set (Fin n → ℝ)) (hA : MeasurableSet A)
    (f : CovarianceTemporalTests.TestSpace μ hK n) : ‖V n (test μ hK A hA f)‖ ≤ ‖V n f‖ := by
  rw [← (G n).norm_map,vector_test μ hK S hS hadmS hcover]
  exact (L2Indicator.norm_linear_le A hA (G n (V n f))).trans_eq ((G n).norm_map _)
end BCCK.CovarianceTemporalMask
