module

public import BCCK.FiniteFactorKernel
public import BCCK.FactorKernelTransport
public import BCCK.WhiteHeatChainRecursion
public import BCCK.AdditiveHeatConvolution
public import BCCK.JointCovarianceEnergy

/-! # Literal colored-chain original product-measure recursion

The deterministic scalar heat chain is the same original physical chain used
in the white branch. Actual last-slot splits derive its full finite spatial
covariance-energy recurrence; earlier time and spatial measures remain distinct.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.ColoredHeatChainMeasure
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

def splitLast (n : ℕ) : (Fin (n + 1) → X) ≃ᵐ X × (Fin n → X) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) (Fin.last n)

theorem splitLast_apply (n : ℕ) (w : Fin (n + 1) → X) :
    splitLast n w = (w (Fin.last n), fun i ↦ w i.castSucc) := by
  change (w (Fin.last n), fun i ↦ w ((Fin.last n).succAbove i)) = _
  simp only [Fin.succAbove_last]

theorem measurePreserving_splitLast (n : ℕ) :
    MeasurePreserving (splitLast (X := X) n)
      (FiniteProductL2Tensor.tupleMeasure μ (n + 1))
      (μ.prod (FiniteProductL2Tensor.tupleMeasure μ n)) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) (Fin.last n)

variable {K : X → X → ℝ≥0∞}

omit [MeasurableSpace X] in
theorem kernel_last (n : ℕ) (x y : Fin (n + 1) → X) :
    FiniteFactorKernel.kernel (K := K) (n + 1) x y =
      K (x (Fin.last n)) (y (Fin.last n)) *
        FiniteFactorKernel.kernel (K := K) n
          (fun i ↦ x i.castSucc) (fun i ↦ y i.castSucc) := by
  simp_rw [FiniteFactorKernel.kernel_product]
  rw [Fin.prod_univ_castSucc, mul_comm]

theorem kernel_pullLast (n : ℕ) :
    FiniteFactorKernel.kernel (K := K) (n + 1) =
      FactorKernelTransport.kernel (splitLast (X := X) n)
        (K := ProductFactorKernel.kernel (K := K)
          (L := FiniteFactorKernel.kernel (K := K) n)) := by
  funext x y
  rw [kernel_last]
  simp only [FactorKernelTransport.kernel, ProductFactorKernel.kernel, splitLast_apply]

variable (hK : Measurable (Function.uncurry K))
include hK in
theorem energy_last (n : ℕ) (F : X × (Fin n → X) → ℝ) (hF : Measurable F) :
    AdmissibleTests.energy (FiniteProductL2Tensor.tupleMeasure μ (n + 1))
      (FiniteFactorKernel.kernel (K := K) (n + 1))
      (fun w ↦ F (w (Fin.last n), fun i ↦ w i.castSucc)) =
      AdmissibleTests.energy (μ.prod (FiniteProductL2Tensor.tupleMeasure μ n))
        (ProductFactorKernel.kernel (K := K) (L := FiniteFactorKernel.kernel (K := K) n)) F := by
  rw [kernel_pullLast]
  have he := FactorKernelTransport.energy
    (FiniteProductL2Tensor.tupleMeasure μ (n + 1))
    (μ.prod (FiniteProductL2Tensor.tupleMeasure μ n)) (splitLast (X := X) n)
    (measurePreserving_splitLast μ n)
    (ProductFactorKernel.measurable_kernel hK (FiniteFactorKernel.measurable_kernel hK n)) hF
  simpa only [splitLast_apply] using he


section Chain
variable (p : ℝ → X → X → ℝ) (initial : ℝ → X → ℝ) (β : ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hi : Measurable (Function.uncurry initial))

def separatedChain (n : ℕ) (T : ℝ) (x : X)
    (q : (Fin n → ℝ) × (Fin n → X)) : ℝ :=
  WhiteHeatChainRecursion.chain p initial β n (fun i ↦ (q.1 i, q.2 i)) T x

def weightedLast (n : ℕ) (T : ℝ) (x : X)
    (q : (ℝ × (Fin n → ℝ)) × (X × (Fin n → X))) : ℝ :=
  β * AdditiveHeatConvolution.kernel p T x (q.1.1, q.2.1) *
    separatedChain p initial β n q.1.1 q.2.1 (q.1.2, q.2.2)

include hp hi in
theorem measurable_weightedLast (n : ℕ) (T : ℝ) (x : X) :
    Measurable (weightedLast p initial β n T x) := by
  have hpast : Measurable (fun q : (ℝ × (Fin n → ℝ)) × (X × (Fin n → X)) ↦
      separatedChain p initial β n q.1.1 q.2.1 (q.1.2, q.2.2)) :=
    (WhiteHeatChainRecursion.measurable_chain p initial β hp hi n).comp
      ((measurable_fst.fst.prodMk measurable_snd.fst).prodMk
        (Measurable.of_eval (fun i ↦
          ((measurable_pi_apply i).comp measurable_fst.snd).prodMk
            ((measurable_pi_apply i).comp measurable_snd.snd))))
  exact (measurable_const.mul
    ((AdditiveHeatConvolution.measurable_kernel p hp T x).comp
      (measurable_fst.fst.prodMk measurable_snd.fst))).mul hpast

omit [MeasurableSpace X] in
theorem separatedChain_last (n : ℕ) (T : ℝ) (x : X)
    (s : Fin (n + 1) → ℝ) (y : Fin (n + 1) → X) :
    separatedChain p initial β (n + 1) T x (s, y) =
      weightedLast p initial β n T x
        ((s (Fin.last n), fun i ↦ s i.castSucc),
          (y (Fin.last n), fun i ↦ y i.castSucc)) := by
  classical
  simp only [weightedLast, separatedChain]
  by_cases hs : 0 < s (Fin.last n) ∧ s (Fin.last n) < T
  · simp only [WhiteHeatChainRecursion.chain, AdditiveHeatConvolution.kernel, mem_Ioo,
      ite_eq_left hs]
  · simp only [WhiteHeatChainRecursion.chain, AdditiveHeatConvolution.kernel, mem_Ioo,
      ite_eq_right hs, mul_zero, zero_mul]

include hK hp hi in
theorem spatial_energy_last (n : ℕ) (T : ℝ) (x : X) (s : Fin (n + 1) → ℝ) :
    AdmissibleTests.energy (FiniteProductL2Tensor.tupleMeasure μ (n + 1))
      (FiniteFactorKernel.kernel (K := K) (n + 1))
      (fun y ↦ separatedChain p initial β (n + 1) T x (s, y)) =
    AdmissibleTests.energy (μ.prod (FiniteProductL2Tensor.tupleMeasure μ n))
      (ProductFactorKernel.kernel (K := K) (L := FiniteFactorKernel.kernel (K := K) n))
      (fun q ↦ weightedLast p initial β n T x
        ((s (Fin.last n), fun i ↦ s i.castSucc), q)) := by
  simp_rw [separatedChain_last p initial β]
  exact energy_last μ hK n _
    ((measurable_weightedLast p initial β hp hi n T x).comp
      (measurable_const.prodMk measurable_id))

def timeMeasure (n : ℕ) :=
  FiniteProductL2Tensor.tupleMeasure TemporalNoise.timeMeasure n

instance timeMeasure_sigmaFinite (n : ℕ) : SigmaFinite (timeMeasure n) := by
  unfold timeMeasure TemporalNoise.timeMeasure
  infer_instance

def energy (n : ℕ) (T : ℝ) (x : X) : ℝ≥0∞ :=
  ∫⁻ s, AdmissibleTests.energy (FiniteProductL2Tensor.tupleMeasure μ n)
    (FiniteFactorKernel.kernel (K := K) n)
    (fun y ↦ separatedChain p initial β n T x (s, y)) ∂timeMeasure n


omit [SigmaFinite μ] in
theorem energy_zero (T : ℝ) (x : X) :
    energy μ p initial β (K := K) 0 T x = ENNReal.ofReal (initial T x ^ 2) := by
  simp only [energy, separatedChain, WhiteHeatChainRecursion.chain,
    AdmissibleTests.energy, AdmissibleTests.covariance, FiniteFactorKernel.kernel]
  simp only [lintegral_const, measure_univ, mul_one, timeMeasure]
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [← pow_two, sq_abs]

include hK hp hi in
theorem energy_last_integral (n : ℕ) (T : ℝ) (x : X) :
    energy μ p initial β (K := K) (n + 1) T x =
      ∫⁻ s, ∫⁻ a, AdmissibleTests.energy
        (μ.prod (FiniteProductL2Tensor.tupleMeasure μ n))
        (ProductFactorKernel.kernel (K := K) (L := FiniteFactorKernel.kernel (K := K) n))
        (fun q ↦ weightedLast p initial β n T x ((s, a), q))
        ∂timeMeasure n ∂TemporalNoise.timeMeasure := by
  let E : (ℝ × (Fin n → ℝ)) → ℝ≥0∞ := fun a ↦
    AdmissibleTests.energy (μ.prod (FiniteProductL2Tensor.tupleMeasure μ n))
      (ProductFactorKernel.kernel (K := K) (L := FiniteFactorKernel.kernel (K := K) n))
      (fun q ↦ weightedLast p initial β n T x (a, q))
  have hE : Measurable E := JointCovarianceEnergy.measurable_section_energy
    (μ.prod (FiniteProductL2Tensor.tupleMeasure μ n))
    (ProductFactorKernel.measurable_kernel hK (FiniteFactorKernel.measurable_kernel hK n))
    (measurable_weightedLast p initial β hp hi n T x)
  have he := (measurePreserving_splitLast TemporalNoise.timeMeasure n).lintegral_comp hE
  change (∫⁻ a, E (splitLast n a) ∂timeMeasure (n + 1)) = _ at he
  unfold energy
  simp_rw [spatial_energy_last μ hK p initial β hp hi]
  calc
    _ = ∫⁻ a, E (splitLast n a) ∂timeMeasure (n + 1) := by
      apply lintegral_congr
      intro a
      rw [splitLast_apply]
    _ = ∫⁻ a, E a ∂TemporalNoise.timeMeasure.prod (timeMeasure n) := he
    _ = _ := lintegral_prod _ hE.aemeasurable

end Chain

end BCCK.ColoredHeatChainMeasure
