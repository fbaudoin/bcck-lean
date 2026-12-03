module
public import BCCK.FactorKernelTransport
public import BCCK.ProductFactorKernel
public import BCCK.FiniteProductL2Tensor

/-! # Original finite tuple factor kernels and full product tests

All finite spatial products use the original Pi measures. Literal kernel,
covariance and signed-potential products retain their extended conventions.
Genuine full factor tests and cutoffs give genuine full joint tests, including
the probability empty-tuple case. No time-white delta factor is introduced.
-/

@[expose] public section
open MeasureTheory UniformSpace Set
open scoped ENNReal TensorProduct
noncomputable section
namespace BCCK.FiniteFactorKernel
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))

/-- The literal finite spatial product factor, with scalar-one empty product. -/
def kernel : (n : ℕ) → (Fin n → X) → (Fin n → X) → ℝ≥0∞
  | 0,_,_ => 1
  | n+1,x,y => K (x 0) (y 0) * kernel n (fun i ↦ x i.succ) (fun i ↦ y i.succ)

include hK in
/-- Joint measurability is retained at every actual finite order. -/
theorem measurable_kernel (n : ℕ) : Measurable (Function.uncurry (kernel (K := K) n)) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hh0 : Measurable (fun q : (Fin (n+1) → X) × (Fin (n+1) → X) ↦
        (q.1 0, q.2 0)) :=
      (((measurable_pi_apply (0 : Fin (n+1))).comp measurable_fst).prodMk
        ((measurable_pi_apply (0 : Fin (n+1))).comp measurable_snd))
    have hhead := hK.comp hh0
    have htail := ih.comp (show Measurable (fun q : (Fin (n+1) → X) × (Fin (n+1) → X) ↦
      ((fun i : Fin n ↦ q.1 i.succ), (fun i : Fin n ↦ q.2 i.succ))) by fun_prop)
    exact hhead.mul htail

omit [MeasurableSpace X] in
/-- The recursive factor is exactly the literal product over original coordinates. -/
theorem kernel_product (n : ℕ) (x y : Fin n → X) :
    kernel (K := K) n x y = ∏ i, K (x i) (y i) := by
  induction n with
  | zero => simp [kernel]
  | succ n ih => rw [kernel, Fin.prod_univ_succ, ih]

/-- The genuine original Pi split retains the literal product factor. -/
theorem kernel_split (n : ℕ) : kernel (K := K) (n+1) =
    FactorKernelTransport.kernel (FiniteProductL2Tensor.split n)
      (K := ProductFactorKernel.kernel (K := K) (L := kernel (K := K) n)) := by
  funext x y
  rfl

/-- A finite tuple belongs to the cutoff when all its coordinates do. -/
def cutoff (n : ℕ) (S : Set X) : Set (Fin n → X) := {x | ∀ i, x i ∈ S}

/-- Original measurable factor cutoffs give measurable original tuple cutoffs. -/
theorem measurableSet_cutoff (n : ℕ) {S : Set X} (hS : MeasurableSet S) :
    MeasurableSet (cutoff n S) := by
  have he : cutoff n S = ⋂ i : Fin n, (fun x : Fin n → X ↦ x i) ⁻¹' S := by
    ext x
    simp [cutoff]
  rw [he]
  exact MeasurableSet.iInter (fun i ↦ hS.preimage (measurable_pi_apply i))

/-- The SAME tuple cutoff is the actual split preimage of the factor rectangle. -/
theorem cutoff_split (n : ℕ) (S : Set X) : cutoff (n+1) S =
    (FiniteProductL2Tensor.split n) ⁻¹' (S ×ˢ cutoff n S) := by
  ext x
  simp only [cutoff, mem_ofPred_eq, mem_preimage, mem_prod]
  exact Fin.forall_fin_succ
omit [MeasurableSpace X] in
/-- The empty tuple cutoff is the whole original zeroth carrier. -/
theorem cutoff_zero (S : Set X) : cutoff 0 S = univ := by
  ext x
  simp [cutoff]

include hK in
/-- Original full factor admissibility DERIVES full finite-product cutoff admissibility. -/
theorem admissible_cutoff {S : Set X}
    (hS : AdmissibleTests.Admissible μ K (S.indicator (fun _ ↦ (1 : ℝ)))) (n : ℕ) :
    AdmissibleTests.Admissible (FiniteProductL2Tensor.tupleMeasure μ n) (kernel (K := K) n)
      ((cutoff n S).indicator (fun _ ↦ (1 : ℝ))) := by
  induction n with
  | zero =>
    rw [cutoff_zero, Set.indicator_univ]
    refine ⟨measurable_const,?_⟩
    simp [AdmissibleTests.energy,AdmissibleTests.covariance,kernel]
  | succ n ih =>
    let F : AdmissibleTests.space (μ.prod (FiniteProductL2Tensor.tupleMeasure μ n))
        (ProductFactorKernel.measurable_kernel hK (measurable_kernel hK n)) :=
      ⟨(S ×ˢ cutoff n S).indicator (fun _ ↦ (1 : ℝ)),
        ProductFactorKernel.admissible_indicator_prod μ (FiniteProductL2Tensor.tupleMeasure μ n)
          hK (measurable_kernel hK n) S (cutoff n S) hS ih⟩
    have hp := (FactorKernelTransport.pullTest (FiniteProductL2Tensor.tupleMeasure μ (n+1))
      (μ.prod (FiniteProductL2Tensor.tupleMeasure μ n)) (FiniteProductL2Tensor.split n)
      (FiniteProductL2Tensor.measurePreserving_split μ n)
      (ProductFactorKernel.measurable_kernel hK (measurable_kernel hK n)) F).property
    have he : (cutoff (n+1) S).indicator (fun _ ↦ (1 : ℝ)) =
        fun x ↦ (S ×ˢ cutoff n S).indicator (fun _ ↦ (1 : ℝ))
          (FiniteProductL2Tensor.split n x) := by
      rw [cutoff_split]
      rfl
    rw [kernel_split, he]
    exact hp

omit [MeasurableSpace X] in
/-- Actual exhaustive factor cutoffs eventually contain every finite original tuple. -/
theorem eventually_mem_cutoff (S : ℕ → Set X)
    (hS : ∀ x, ∀ᶠ k in Filter.atTop, x ∈ S k) (n : ℕ) (x : Fin n → X) :
    ∀ᶠ k in Filter.atTop, x ∈ cutoff n (S k) :=
  Filter.eventually_all.mpr (fun i ↦ hS (x i))
/-- Every finite product of original full tests is an ACTUAL full tuple test. -/
def productTest : (n : ℕ) → (Fin n → AdmissibleTests.space μ hK) →
    AdmissibleTests.space (FiniteProductL2Tensor.tupleMeasure μ n) (measurable_kernel hK n)
  | 0,_ => ⟨fun _ ↦ (1 : ℝ), measurable_const, by
      simp [AdmissibleTests.energy,AdmissibleTests.covariance,kernel]⟩
  | n+1,f => FactorKernelTransport.pullTest
      (FiniteProductL2Tensor.tupleMeasure μ (n+1))
      (μ.prod (FiniteProductL2Tensor.tupleMeasure μ n)) (FiniteProductL2Tensor.split n)
      (FiniteProductL2Tensor.measurePreserving_split μ n)
      (ProductFactorKernel.measurable_kernel hK (measurable_kernel hK n))
      (ProductFactorKernel.test μ (FiniteProductL2Tensor.tupleMeasure μ n)
        hK (measurable_kernel hK n) (f 0) (productTest n (fun i ↦ f i.succ)))

/-- The constructed full test retains the literal original raw product. -/
theorem productTest_apply (n : ℕ) (f : Fin n → AdmissibleTests.space μ hK) (x : Fin n → X) :
    (productTest μ hK n f : (Fin n → X) → ℝ) x = ∏ i, (f i : X → ℝ) (x i) := by
  induction n with
  | zero => simp [productTest]
  | succ n ih =>
    change (f 0 : X → ℝ) (x 0) *
      (productTest μ hK n (fun i ↦ f i.succ) : (Fin n → X) → ℝ) (fun i ↦ x i.succ) = _
    rw [Fin.prod_univ_succ, ih]

/-- The actual signed product potential factors at every original tuple. -/
theorem potential_product (n : ℕ) (f : Fin n → X → ℝ) (x : Fin n → X) :
    AdmissiblePotential.potential (FiniteProductL2Tensor.tupleMeasure μ n) (kernel (K := K) n)
      (fun y ↦ ∏ i, f i (y i)) x =
      ∏ i, AdmissiblePotential.potential μ K (f i) (x i) := by
  induction n with
  | zero => simp [AdmissiblePotential.potential,kernel]
  | succ n ih =>
    have he : (fun y : Fin (n+1) → X ↦ ∏ i, f i (y i)) =
        fun y ↦ f 0 (FiniteProductL2Tensor.split n y).1 *
          ∏ i : Fin n, f i.succ ((FiniteProductL2Tensor.split n y).2 i) := by
      funext y
      exact Fin.prod_univ_succ _
    rw [kernel_split,he]
    rw [FactorKernelTransport.potential (FiniteProductL2Tensor.tupleMeasure μ (n+1))
      (μ.prod (FiniteProductL2Tensor.tupleMeasure μ n)) (FiniteProductL2Tensor.split n)
      (FiniteProductL2Tensor.measurePreserving_split μ n)
      (fun q ↦ f 0 q.1 * ∏ i : Fin n, f i.succ (q.2 i)) x]
    rw [ProductFactorKernel.potential μ (FiniteProductL2Tensor.tupleMeasure μ n)
      (K := K) (L := kernel (K := K) n) (f 0)
      (fun z : Fin n → X ↦ ∏ i, f i.succ (z i)) (FiniteProductL2Tensor.split n x),
      ih, Fin.prod_univ_succ]
    rfl
/-- Its genuine L² representative is the product of the original factor transforms. -/
theorem transform_productTest_ae (n : ℕ) (f : Fin n → AdmissibleTests.space μ hK) :
    AdmissiblePotential.transform (FiniteProductL2Tensor.tupleMeasure μ n) (measurable_kernel hK n)
      (productTest μ hK n f) =ᵐ[FiniteProductL2Tensor.tupleMeasure μ n]
      (fun x ↦ ∏ i, AdmissiblePotential.transform μ hK (f i) (x i)) := by
  have hf : (productTest μ hK n f : (Fin n → X) → ℝ) =
      fun x ↦ ∏ i, (f i : X → ℝ) (x i) := funext (productTest_apply μ hK n f)
  have hi (i : Fin n) := (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ μ) i).ae
    (AdmissiblePotential.transform_ae_eq μ hK (f i))
  have hall : ∀ᵐ x ∂FiniteProductL2Tensor.tupleMeasure μ n,
      ∀ i : Fin n, AdmissiblePotential.transform μ hK (f i) (x i) =
        AdmissiblePotential.potential μ K (f i : X → ℝ) (x i) :=
    Filter.eventually_all.mpr hi
  filter_upwards [AdmissiblePotential.transform_ae_eq
    (FiniteProductL2Tensor.tupleMeasure μ n) (measurable_kernel hK n) (productTest μ hK n f),
    hall] with x hx hall
  rw [hf,potential_product] at hx
  exact hx.trans (Finset.prod_congr rfl (fun i _ ↦ (hall i).symm))
include hK in
/-- Original covariance is exactly the finite product, including infinite values. -/
theorem covariance_product (n : ℕ) (x y : Fin n → X) :
    AdmissibleTests.covariance (FiniteProductL2Tensor.tupleMeasure μ n) (kernel (K := K) n) x y =
      ∏ i, AdmissibleTests.covariance μ K (x i) (y i) := by
  induction n with
  | zero => simp [AdmissibleTests.covariance,kernel]
  | succ n ih =>
    rw [kernel_split, FactorKernelTransport.covariance
      (FiniteProductL2Tensor.tupleMeasure μ (n+1))
      (μ.prod (FiniteProductL2Tensor.tupleMeasure μ n)) (FiniteProductL2Tensor.split n)
      (FiniteProductL2Tensor.measurePreserving_split μ n)
      (ProductFactorKernel.measurable_kernel hK (measurable_kernel hK n)) x y,
      ProductFactorKernel.covariance μ (FiniteProductL2Tensor.tupleMeasure μ n)
        hK (measurable_kernel hK n)
        (FiniteProductL2Tensor.split n x) (FiniteProductL2Tensor.split n y),
      ih, Fin.prod_univ_succ]
    rfl
end BCCK.FiniteFactorKernel
