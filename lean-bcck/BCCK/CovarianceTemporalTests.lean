module

public import BCCK.CovarianceTemporalTensor
public import BCCK.JointCovarianceTests
public import BCCK.TemporalTensorPermutation
public import BCCK.FiniteCovariancePermutation

/-! # Actual linear and permutation transport of full temporal covariance tests

Original full joint tests map linearly to the original completed temporal
tensor space by derived a.e. covariance-null sections. Genuine time/spatial
permutation laws give completed equivariance. Literal raw factorial averages
then coincide with the actual completed tensor averaging operator.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.CovarianceTemporalTests
open PAM.OrderedWienerTensor
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
  (S : ℕ → Set X) (hS : ∀ k, MeasurableSet (S k))
  (hadmS : ∀ k, AdmissibleTests.Admissible μ K ((S k).indicator (fun _ ↦ (1 : ℝ))))
  (hcover : ∀ x, ∀ᶠ k in Filter.atTop, x ∈ S k)
local notation "Base" => SobolevCompletion.Hilbert (AdmissiblePotential.transform μ hK)
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ
local notation "FK" => FiniteFactorKernel.kernel (K := K)
local notation "hFK" => FiniteFactorKernel.measurable_kernel hK
local notation "E" => CovarianceTemporalTensor.equivalence μ hK S hS hadmS hcover

private theorem eq_of_image {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V ≃ₗᵢ[ℝ] W) {x y : V}
    (h : L x = L y) : x = y := L.injective h

abbrev TestSpace (n : ℕ) := JointCovarianceTests.space (TM n) (PX n) (hFK n)

def vector (n : ℕ) (f : TestSpace μ hK n) : HilbertPower (TemporalNoise.Space Base) n :=
  CovarianceTemporalTensor.ofEnergy μ hK S hS hadmS hcover n f f.property.1 f.property.2

theorem vector_sections (n : ℕ) (f : TestSpace μ hK n) :
    ∀ᵐ a ∂TM n, ∃ ha : AdmissibleTests.Admissible (PX n) (FK n)
      (fun x ↦ (f : (Fin n → ℝ) × (Fin n → X) → ℝ) (a, x)),
      E n (vector μ hK S hS hadmS hcover n f) a =
        SobolevCompletion.embed (AdmissiblePotential.transform (PX n) (hFK n))
          ⟨fun x ↦ (f : (Fin n → ℝ) × (Fin n → X) → ℝ) (a, x), ha⟩ :=
  CovarianceTemporalTensor.ofEnergy_sections μ hK S hS hadmS hcover n f
    f.property.1 f.property.2

theorem vector_add (n : ℕ) (f g : TestSpace μ hK n) :
    vector μ hK S hS hadmS hcover n (f + g) =
      vector μ hK S hS hadmS hcover n f + vector μ hK S hS hadmS hcover n g := by
  apply eq_of_image (E n)
  conv_rhs => rw [map_add]
  apply Lp.ext
  filter_upwards [vector_sections μ hK S hS hadmS hcover n (f + g),
    vector_sections μ hK S hS hadmS hcover n f, vector_sections μ hK S hS hadmS hcover n g,
    Lp.coeFn_add (E n (vector μ hK S hS hadmS hcover n f))
      (E n (vector μ hK S hS hadmS hcover n g))] with a hs hf hg hsum
  change _ = E n (vector μ hK S hS hadmS hcover n f) a +
    E n (vector μ hK S hS hadmS hcover n g) a at hsum
  obtain ⟨hs, hes⟩ := hs
  obtain ⟨hf, hef⟩ := hf
  obtain ⟨hg, heg⟩ := hg
  let F : AdmissibleTests.space (PX n) (hFK n) :=
    ⟨fun x ↦ (f : (Fin n → ℝ) × (Fin n → X) → ℝ) (a, x), hf⟩
  let G : AdmissibleTests.space (PX n) (hFK n) :=
    ⟨fun x ↦ (g : (Fin n → ℝ) × (Fin n → X) → ℝ) (a, x), hg⟩
  have heq : (⟨fun x ↦ ((f + g : TestSpace μ hK n) :
      (Fin n → ℝ) × (Fin n → X) → ℝ) (a, x), hs⟩ :
        AdmissibleTests.space (PX n) (hFK n)) = F + G := by
    apply Subtype.ext
    funext x
    rfl
  have hemb := (congrArg (SobolevCompletion.embed
    (AdmissiblePotential.transform (PX n) (hFK n))) heq).trans
      ((SobolevCompletion.embed (AdmissiblePotential.transform (PX n) (hFK n))).map_add F G)
  exact hes.trans (hemb.trans ((congrArg₂ (fun x y ↦ x + y) hef heg).symm.trans hsum.symm))

theorem vector_smul (n : ℕ) (c : ℝ) (f : TestSpace μ hK n) :
    vector μ hK S hS hadmS hcover n (c • f) = c • vector μ hK S hS hadmS hcover n f := by
  apply eq_of_image (E n)
  conv_rhs => rw [map_smul]
  apply Lp.ext
  filter_upwards [vector_sections μ hK S hS hadmS hcover n (c • f),
    vector_sections μ hK S hS hadmS hcover n f,
    Lp.coeFn_smul c (E n (vector μ hK S hS hadmS hcover n f))] with a hs hf hsmul
  change _ = c • E n (vector μ hK S hS hadmS hcover n f) a at hsmul
  obtain ⟨hs, hes⟩ := hs
  obtain ⟨hf, hef⟩ := hf
  rw [hes]
  conv_rhs => rw [hsmul, hef]
  let F : AdmissibleTests.space (PX n) (hFK n) :=
    ⟨fun x ↦ (f : (Fin n → ℝ) × (Fin n → X) → ℝ) (a, x), hf⟩
  have heq : (⟨fun x ↦ ((c • f : TestSpace μ hK n) :
      (Fin n → ℝ) × (Fin n → X) → ℝ) (a, x), hs⟩ :
        AdmissibleTests.space (PX n) (hFK n)) = c • F := by
    apply Subtype.ext
    funext x
    rfl
  rw [heq, map_smul]

def linearMap (n : ℕ) : TestSpace μ hK n →ₗ[ℝ] HilbertPower (TemporalNoise.Space Base) n where
  toFun := vector μ hK S hS hadmS hcover n
  map_add' := vector_add μ hK S hS hadmS hcover n
  map_smul' := vector_smul μ hK S hS hadmS hcover n


local notation "G" => TemporalTensorRealization.equivalence Base
local notation "F" => FiniteCovarianceTensor.equivalence μ hK S hS hadmS hcover

def testPermutation {n : ℕ} (p : Equiv.Perm (Fin n)) (f : TestSpace μ hK n) :
    TestSpace μ hK n :=
  ⟨FiniteJointCovariance.slotPermute p.symm f, FiniteJointCovariance.slotPermute_mem μ hK p.symm
    f.property⟩

theorem value_ae (n : ℕ) (h : HilbertPower (TemporalNoise.Space Base) n) :
    E n h =ᵐ[TM n] (fun a ↦ F n (G n h a)) :=
  HilbertLpTransport.equivalence_ae (TM n) (F n) (G n h)

theorem temporal_sections (n : ℕ) (f : TestSpace μ hK n) :
    ∀ᵐ a ∂TM n, ∃ ha : AdmissibleTests.Admissible (PX n) (FK n)
      (fun x ↦ (f : (Fin n → ℝ) × (Fin n → X) → ℝ) (a, x)),
      G n (vector μ hK S hS hadmS hcover n f) a =
        FiniteCovarianceTensor.ofTest μ hK S hS hadmS hcover n
          ⟨fun x ↦ (f : (Fin n → ℝ) × (Fin n → X) → ℝ) (a, x), ha⟩ := by
  filter_upwards [vector_sections μ hK S hS hadmS hcover n f,
    value_ae μ hK S hS hadmS hcover n (vector μ hK S hS hadmS hcover n f)] with a hs hv
  obtain ⟨ha, he⟩ := hs
  refine ⟨ha, eq_of_image (F n) ?_⟩
  have hF : F n (FiniteCovarianceTensor.ofTest μ hK S hS hadmS hcover n
      ⟨fun x ↦ (f : (Fin n → ℝ) × (Fin n → X) → ℝ) (a, x), ha⟩) =
      SobolevCompletion.embed (AdmissiblePotential.transform (PX n) (hFK n))
        ⟨fun x ↦ (f : (Fin n → ℝ) × (Fin n → X) → ℝ) (a, x), ha⟩ :=
    (F n).apply_symm_apply _
  exact hv.symm.trans (he.trans hF.symm)

theorem vector_permute {n : ℕ} (p : Equiv.Perm (Fin n)) (f : TestSpace μ hK n) :
    permute (TemporalNoise.Space Base) p (vector μ hK S hS hadmS hcover n f) =
      vector μ hK S hS hadmS hcover n (testPermutation μ hK p f) := by
  apply eq_of_image (G n)
  have he := TemporalTensorPermutation.equiv_permute Base p
    (vector μ hK S hS hadmS hcover n f)
  apply he.trans
  apply Lp.ext
  have hp := (FiniteProductL2Tensor.measurePreserving_permutation
    TemporalNoise.timeMeasure p).quasiMeasurePreserving.ae
      (temporal_sections μ hK S hS hadmS hcover n f)
  filter_upwards [TemporalTensorPermutation.action_ae Base p
      (G n (vector μ hK S hS hadmS hcover n f)), hp,
    temporal_sections μ hK S hS hadmS hcover n (testPermutation μ hK p f)]
    with a ha hp hq
  obtain ⟨hfp, hgp⟩ := hp
  obtain ⟨hfq, hgq⟩ := hq
  let fp : AdmissibleTests.space (PX n) (hFK n) :=
    ⟨fun x ↦ (f : (Fin n → ℝ) × (Fin n → X) → ℝ)
      (FiniteProductL2Tensor.coordinatePermutation p a, x), hfp⟩
  let fq : AdmissibleTests.space (PX n) (hFK n) :=
    ⟨fun x ↦ (testPermutation μ hK p f : (Fin n → ℝ) × (Fin n → X) → ℝ) (a, x), hfq⟩
  have htests : fq = FiniteCovariancePermutation.testPermutation μ hK p fp := by
    apply Subtype.ext
    funext x
    change (f : (Fin n → ℝ) × (Fin n → X) → ℝ) (a ∘ p.symm, x ∘ p.symm) =
      (f : (Fin n → ℝ) × (Fin n → X) → ℝ)
        (FiniteProductL2Tensor.coordinatePermutation p a,
          FiniteProductL2Tensor.coordinatePermutation p x)
    simp only [FiniteProductL2Tensor.coordinatePermutation_apply]
  have hEq : permute Base p (FiniteCovarianceTensor.ofTest μ hK S hS hadmS hcover n fp) =
      FiniteCovarianceTensor.ofTest μ hK S hS hadmS hcover n fq := by
    apply eq_of_image (F n)
    have hleft := FiniteCovariancePermutation.equivalence_permute_test μ hK S hS hadmS hcover p fp
    have hright : F n (FiniteCovarianceTensor.ofTest μ hK S hS hadmS hcover n fq) =
        SobolevCompletion.embed (AdmissiblePotential.transform (PX n) (hFK n)) fq :=
      (F n).apply_symm_apply _
    exact hleft.trans ((congrArg (SobolevCompletion.embed
      (AdmissiblePotential.transform (PX n) (hFK n))) htests).symm.trans hright.symm)
  exact ha.trans ((congrArg (permute Base p) hgp).trans (hEq.trans hgq.symm))


def averageTest (n : ℕ) (f : TestSpace μ hK n) : TestSpace μ hK n :=
  (n.factorial : ℝ)⁻¹ • ∑ p : Equiv.Perm (Fin n), testPermutation μ hK p f

theorem vector_averageTest (n : ℕ) (f : TestSpace μ hK n) :
    vector μ hK S hS hadmS hcover n (averageTest μ hK n f) =
      average (TemporalNoise.Space Base) n (vector μ hK S hS hadmS hcover n f) := by
  classical
  calc
    _ = (n.factorial : ℝ)⁻¹ • ∑ p : Equiv.Perm (Fin n),
        vector μ hK S hS hadmS hcover n (testPermutation μ hK p f) := by
      change (linearMap μ hK S hS hadmS hcover n)
        ((n.factorial : ℝ)⁻¹ • ∑ p : Equiv.Perm (Fin n), testPermutation μ hK p f) = _
      rw [map_smul, map_sum]
      rfl
    _ = (n.factorial : ℝ)⁻¹ • ∑ p : Equiv.Perm (Fin n),
        permute (TemporalNoise.Space Base) p (vector μ hK S hS hadmS hcover n f) := by
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      exact (vector_permute μ hK S hS hadmS hcover p f).symm
    _ = PAM.OrderedWienerTensor.average (TemporalNoise.Space Base) n
        (vector μ hK S hS hadmS hcover n f) := by
      conv_rhs =>
        unfold PAM.OrderedWienerTensor.average
        simp only [smul_apply, sum_apply, LinearIsometry.coe_toContinuousLinearMap]

theorem averageTest_apply (n : ℕ) (f : TestSpace μ hK n)
    (a : Fin n → ℝ) (x : Fin n → X) :
    (averageTest μ hK n f : (Fin n → ℝ) × (Fin n → X) → ℝ) (a, x) =
      FiniteJointCovariance.scalarAverage n f (a, x) := by
  classical
  simp only [averageTest, Submodule.coe_smul, Submodule.coe_sum, Pi.smul_apply,
    smul_eq_mul, Finset.sum_apply, testPermutation, FiniteJointCovariance.scalarAverage,
    FiniteJointCovariance.slotPermute]
  congr 1
  let invPerm : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    ⟨Equiv.symm, Equiv.symm, Equiv.symm_symm, Equiv.symm_symm⟩
  exact Equiv.sum_comp invPerm
    (fun p : Equiv.Perm (Fin n) ↦ (f : (Fin n → ℝ) × (Fin n → X) → ℝ) (a ∘ p, x ∘ p))

end BCCK.CovarianceTemporalTests
