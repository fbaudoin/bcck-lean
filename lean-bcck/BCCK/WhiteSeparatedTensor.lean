module

public import BCCK.WhiteTupleMeasureSplit
public import BCCK.TemporalTensorRealization
public import BCCK.NestedL2Sections
public import BCCK.WhiteHeatTensor

/-! # Actual white tensor realizations agree on separated finite time and space -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
namespace BCCK.WhiteSeparatedTensor
open PAM.OrderedWienerTensor

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
local notation "H" => Lp ℝ 2 μ
local notation "T" => WhiteNoiseSpace.Space μ
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ
local notation "P" => WhiteHeatChainMeasure.tuple μ
local notation "F" => TemporalTensorRealization.equivalence H
local notation "E" => FiniteProductL2Tensor.equivalence μ
local notation "W" => WhiteHeatTensor.equivalence μ
local notation "B" => WhiteProductNoise.equivalence μ

def separated (n : ℕ) : HilbertPower T n →ₗᵢ[ℝ] Lp ℝ 2 ((TM n).prod (PX n)) :=
  (HilbertFieldRealization.product (TM n) (PX n) (E n).toLinearIsometry).comp
    (F n).toLinearIsometry

theorem separated_sections (n : ℕ) (u : HilbertPower T n) :
    ∀ᵐ a ∂TM n, (fun x ↦ separated μ n u (a,x)) =ᵐ[PX n]
      (E n (F n u a) : (Fin n → X) → ℝ) :=
  NestedL2Sections.hilbert_sections (TM n) (PX n) (E n).toLinearIsometry (F n u)

def fromTuple (n : ℕ) : Lp ℝ 2 (P n) ≃ₗᵢ[ℝ] Lp ℝ 2 ((TM n).prod (PX n)) :=
  FiniteProductL2Tensor.pullback ((TM n).prod (PX n)) (P n)
    (WhiteTupleMeasureSplit.split (X := X) n).symm
    ((WhiteTupleMeasureSplit.measurePreserving_split μ n).symm
      (WhiteTupleMeasureSplit.split (X := X) n))

theorem fromTuple_ae (n : ℕ) (u : Lp ℝ 2 (P n)) :
    fromTuple μ n u =ᵐ[(TM n).prod (PX n)]
      fun q ↦ u (fun i ↦ (q.1 i,q.2 i)) :=
  Lp.coeFn_compMeasurePreserving u
    ((WhiteTupleMeasureSplit.measurePreserving_split μ n).symm
      (WhiteTupleMeasureSplit.split (X := X) n))

theorem white_pure_ae (n : ℕ) (f : Fin n → T) :
    W n (pureHilbert T f) =ᵐ[P n] fun w ↦ ∏ i, B (f i) (w i) := by
  rw [WhiteHeatTensor.equivalence]
  change FiniteProductL2Tensor.equivalence (WhiteHeatChainMeasure.base μ) n
    (HilbertTensorTransport.completedMap (B).toLinearIsometry n (pureHilbert T f)) =ᵐ[P n] _
  rw [HilbertTensorTransport.completedMap_pure]
  exact FiniteProductL2Tensor.equivalence_pure_ae (WhiteHeatChainMeasure.base μ) n (fun i ↦ B (f i))

theorem separated_pure_ae (n : ℕ) (f : Fin n → T) :
    separated μ n (pureHilbert T f) =ᵐ[(TM n).prod (PX n)]
      fun q ↦ ∏ i, B (f i) (q.1 i,q.2 i) := by
  apply (Measure.ae_prod_iff_ae_ae (p := fun q ↦
    separated μ n (pureHilbert T f) q = ∏ i, B (f i) (q.1 i,q.2 i)) ?_).mpr
  · have hs (i : Fin n) := (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n ↦ TemporalNoise.timeMeasure) i).ae
        (NestedL2Sections.embedding_sections TemporalNoise.timeMeasure μ (f i))
    filter_upwards [separated_sections μ n (pureHilbert T f),
      TemporalTensorRealization.equivalence_pure_ae H n f, ae_all_iff.mpr hs] with a ha hf hsecs
    rw [hf] at ha
    have hs' (i : Fin n) :=
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ μ) i).ae (hsecs i)
    filter_upwards [ha, FiniteProductL2Tensor.equivalence_pure_ae μ n (fun i ↦ f i (a i)),
      ae_all_iff.mpr hs'] with x h1 h2 h3
    refine h1.trans (h2.trans ?_)
    exact Finset.prod_congr rfl (fun i _ ↦ (h3 i).symm)
  · apply measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
    apply Finset.measurable_prod
    intro i _
    exact (Lp.stronglyMeasurable (B (f i))).measurable.comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))

theorem separated_eq_fromTuple (n : ℕ) (u : HilbertPower T n) :
    separated μ n u = fromTuple μ n (W n u) := by
  have he := continuousLinearMap_ext_pure T (separated μ n).toContinuousLinearMap
    ((fromTuple μ n).toLinearIsometry.toContinuousLinearMap.comp
      (W n).toLinearIsometry.toContinuousLinearMap) (fun f ↦ by
    apply Lp.ext
    have hs := ((WhiteTupleMeasureSplit.measurePreserving_split μ n).symm
      (WhiteTupleMeasureSplit.split (X := X) n)).quasiMeasurePreserving.ae_eq_comp
        (white_pure_ae μ n f)
    filter_upwards [separated_pure_ae μ n f, fromTuple_ae μ n (W n (pureHilbert T f)), hs]
      with q h1 h2 h3
    exact h1.trans ((h2.trans h3).symm))
  exact congrArg (fun L ↦ L u) he

end BCCK.WhiteSeparatedTensor
