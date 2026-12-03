module
public import BCCK.FundamentalKernel
public import BCCK.ColoredHeatChainEnergy

/-! # The original colored endpoint chain on its late half -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.FundamentalColoredHalf
open ColoredHeatChainMeasure

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
  (p : ℝ → X → X → ℝ) (β : ℝ)
  (hp : Measurable (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2))

/-- The original full factor-kernel covariance energy of the endpoint chain. -/
def energy (n : ℕ) (T : ℝ) (x y : X) : ℝ≥0∞ :=
  ColoredHeatChainMeasure.energy μ p (fun s z ↦ p s z y) β (K := K) n T x

/-- The original energy restricted to tuples whose last time is in the late half. -/
def lateEnergy (n : ℕ) (T : ℝ) (x y : X) : ℝ≥0∞ :=
  ∫⁻ s in {s | T/2 ≤ s (Fin.last n)}, AdmissibleTests.energy
    (FiniteProductL2Tensor.tupleMeasure μ (n+1)) (FiniteFactorKernel.kernel (K := K) (n+1))
    (fun w ↦ separatedChain p (fun s z ↦ p s z y) β (n+1) T x (s,w))
    ∂timeMeasure (n+1)

include hK hp in
theorem lateEnergy_eq (n : ℕ) (T : ℝ) (x y : X) :
    lateEnergy μ p β (K := K) n T x y =
      ∫⁻ s in Ico (T/2) T ∩ Ioi 0, ∫⁻ a, AdmissibleTests.energy
        (μ.prod (FiniteProductL2Tensor.tupleMeasure μ n))
        (ProductFactorKernel.kernel (K := K) (L := FiniteFactorKernel.kernel (K := K) n))
        (fun q ↦ weightedLast p (fun s z ↦ p s z y) β n T x ((s,a),q))
        ∂timeMeasure n := by
  let initial := fun s z ↦ p s z y
  have hi : Measurable (Function.uncurry initial) :=
    hp.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  let E : (ℝ × (Fin n → ℝ)) → ℝ≥0∞ := fun a ↦
    AdmissibleTests.energy (μ.prod (FiniteProductL2Tensor.tupleMeasure μ n))
      (ProductFactorKernel.kernel (K := K) (L := FiniteFactorKernel.kernel (K := K) n))
      (fun q ↦ weightedLast p initial β n T x (a,q))
  have hE : Measurable E := JointCovarianceEnergy.measurable_section_energy
    (μ.prod (FiniteProductL2Tensor.tupleMeasure μ n))
    (ProductFactorKernel.measurable_kernel hK (FiniteFactorKernel.measurable_kernel hK n))
    (measurable_weightedLast p initial β hp hi n T x)
  let L : Set ℝ := Ici (T/2)
  have hL : MeasurableSet L := measurableSet_Ici
  let F := fun a : ℝ × (Fin n → ℝ) ↦ L.indicator (fun _ ↦ E a) a.1
  have hF : Measurable F := by
    change Measurable (fun a ↦ if a.1 ∈ L then E a else 0)
    exact Measurable.ite (measurable_fst hL) hE measurable_const
  have hsL : MeasurableSet {s : Fin (n+1) → ℝ | T/2 ≤ s (Fin.last n)} :=
    measurableSet_le measurable_const (measurable_pi_apply _)
  have he := (measurePreserving_splitLast TemporalNoise.timeMeasure n).lintegral_comp hF
  unfold lateEnergy
  rw [← lintegral_indicator hsL]
  calc
    _ = ∫⁻ a, F (splitLast n a) ∂timeMeasure (n+1) := by
      apply lintegral_congr
      intro a
      rw [splitLast_apply]
      by_cases ha : a (Fin.last n) ∈ L
      · rw [indicator_of_mem (show a ∈ {s | T/2 ≤ s (Fin.last n)} from ha)]
        simp only [F, indicator_of_mem ha]
        exact spatial_energy_last μ hK p initial β hp hi n T x a
      · rw [indicator_of_notMem (show a ∉ {s | T/2 ≤ s (Fin.last n)} from ha)]
        simp only [F, indicator_of_notMem ha]
    _ = ∫⁻ a, F a ∂TemporalNoise.timeMeasure.prod (timeMeasure n) := he
    _ = ∫⁻ a, ∫⁻ b, F (a,b) ∂timeMeasure n ∂TemporalNoise.timeMeasure :=
      lintegral_prod _ hF.aemeasurable
    _ = _ := by
      rw [← Measure.restrict_restrict measurableSet_Ico, ← lintegral_indicator measurableSet_Ico]
      apply lintegral_congr
      intro a
      by_cases h : a ∈ Ico (T/2) T
      · rw [indicator_of_mem h]
        simp only [F, indicator_of_mem (show a ∈ L from h.1), E]
        rfl
      · rw [indicator_of_notMem h]
        by_cases ha : a ∈ L
        · have ht : a ∉ Ioo (0:ℝ) T := fun ht ↦ h ⟨ha,ht.2⟩
          have hz (b : Fin n → ℝ) : (fun q ↦ weightedLast p initial β n T x ((a,b),q)) =
              (0 : X × (Fin n → X) → ℝ) := by
            funext q
            simp [weightedLast,AdditiveHeatConvolution.kernel,ht]
          simp only [F,indicator_of_mem ha,E,hz,AdmissibleTests.energy_zero,lintegral_zero]
        · simp only [F,indicator_of_notMem ha,lintegral_zero]

include hK hp in
theorem lateEnergy_le (n : ℕ) (T : ℝ) (x y : X) (M : ℝ → ℝ≥0∞)
    (hprior : ∀ s ∈ Ico (T/2) T ∩ Ioi 0, ∀ z, energy μ p β (K := K) n s z y ≤ M s) :
    lateEnergy μ p β (K := K) n T x y ≤
      ∫⁻ s in Ico (T/2) T ∩ Ioi 0, M s * AdmissibleTests.energy μ K
        (fun z ↦ β * p (T-s) x z) := by
  rw [lateEnergy_eq μ hK p β hp]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ico.inter measurableSet_Ioi)] with s hs
  let initial := fun s z ↦ p s z y
  have hi : Measurable (Function.uncurry initial) :=
    hp.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hF : Measurable (fun q : ((Fin n → ℝ) × X) × (Fin n → X) ↦
      separatedChain p initial β n s q.1.2 (q.1.1, q.2)) :=
    (WhiteHeatChainRecursion.measurable_chain p initial β hp hi n).comp
      ((measurable_const.prodMk measurable_fst.snd).prodMk
        (Measurable.of_eval (fun i ↦
          ((measurable_pi_apply i).comp measurable_fst.fst).prodMk
            ((measurable_pi_apply i).comp measurable_snd))))
  have he := ExtendedCovarianceEnergy.integrated_product_weighted_energy_le
    (timeMeasure n) μ (FiniteProductL2Tensor.tupleMeasure μ n)
    hK (FiniteFactorKernel.measurable_kernel hK n)
    (fun q : ((Fin n → ℝ) × X) × (Fin n → X) ↦
      separatedChain p initial β n s q.1.2 (q.1.1, q.2)) hF
    (fun z ↦ β * p (T-s) x z)
    (measurable_const.mul (hp.comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id)))) (M s) (hprior s hs)
  have ht : s ∈ Ioo 0 T := ⟨hs.2, hs.1.2⟩
  simpa only [weightedLast, AdditiveHeatConvolution.kernel, ite_eq_left ht, initial] using he

end BCCK.FundamentalColoredHalf
