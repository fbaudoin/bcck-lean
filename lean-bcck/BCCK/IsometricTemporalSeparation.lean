module

public import BCCK.WhiteTupleMeasureSplit
public import BCCK.TemporalTensorRealization
public import BCCK.NestedL2Sections
public import BCCK.IsometricChronologicalRows
public import BCCK.CovarianceTemporalTests
public import BCCK.CovarianceTemporalPhysical

/-! # Actual time-space separation and the original signed product potential

Factorwise spatial isometries retain the original mixed and separated finite
product measures. The canonical full-test realization agrees on every completed
tensor, and actual admissible joint tests retain their signed product potentials.
No onto spatial realization or raw-test equals potential premise is assumed.
-/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
namespace BCCK.IsometricTemporalSeparation
open PAM.OrderedWienerTensor

universe u
variable {X H : Type u} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (J : H →ₗᵢ[ℝ] Lp ℝ 2 μ)
local notation "T" => TemporalNoise.Space H
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ
local notation "P" => WhiteHeatChainMeasure.tuple μ
local notation "F" => TemporalTensorRealization.equivalence H
local notation "W" => IsometricChronologicalRows.physical μ J
local notation "B" => IsometricChronologicalRows.temporal μ J

/-- Genuine factorwise spatial isometry on every original completed tensor power. -/
def spatial (n : ℕ) : HilbertPower H n →ₗᵢ[ℝ] Lp ℝ 2 (PX n) :=
  (FiniteProductL2Tensor.equivalence μ n).toLinearIsometry.comp
    (HilbertTensorTransport.completedMap J n)

local notation "E" => spatial μ J

/-- Every pure spatial tensor retains the product of its actual factor representatives. -/
theorem spatial_pure_ae (n : ℕ) (f : Fin n → H) :
    E n (pureHilbert H f) =ᵐ[PX n] (fun x ↦ ∏ i, J (f i) (x i)) := by
  change FiniteProductL2Tensor.equivalence μ n
    (HilbertTensorTransport.completedMap J n (pureHilbert H f)) =ᵐ[PX n] _
  rw [HilbertTensorTransport.completedMap_pure]
  exact FiniteProductL2Tensor.equivalence_pure_ae μ n _

/-- Actual original positive-time/spatially separated scalar realization. -/
def separated (n : ℕ) : HilbertPower T n →ₗᵢ[ℝ] Lp ℝ 2 ((TM n).prod (PX n)) :=
  (HilbertFieldRealization.product (TM n) (PX n) (E n)).comp
    (F n).toLinearIsometry

/-- Original time sections keep their actual spatial tensor class. -/
theorem separated_sections (n : ℕ) (u : HilbertPower T n) :
    ∀ᵐ a ∂TM n, (fun x ↦ separated μ J n u (a,x)) =ᵐ[PX n]
      (E n (F n u a) : (Fin n → X) → ℝ) :=
  NestedL2Sections.hilbert_sections (TM n) (PX n) (E n) (F n u)

/-- The genuine original finite mixed-to-separated measure equivalence. -/
def fromTuple (n : ℕ) : Lp ℝ 2 (P n) ≃ₗᵢ[ℝ] Lp ℝ 2 ((TM n).prod (PX n)) :=
  FiniteProductL2Tensor.pullback ((TM n).prod (PX n)) (P n)
    (WhiteTupleMeasureSplit.split (X := X) n).symm
    ((WhiteTupleMeasureSplit.measurePreserving_split μ n).symm
      (WhiteTupleMeasureSplit.split (X := X) n))

/-- Literal representative of the original coordinate measure transport. -/
theorem fromTuple_ae (n : ℕ) (u : Lp ℝ 2 (P n)) :
    fromTuple μ n u =ᵐ[(TM n).prod (PX n)]
      fun q ↦ u (fun i ↦ (q.1 i,q.2 i)) :=
  Lp.coeFn_compMeasurePreserving u
    ((WhiteTupleMeasureSplit.measurePreserving_split μ n).symm
      (WhiteTupleMeasureSplit.split (X := X) n))

/-- Pure mixed tensors retain all actual temporal-spatial factor classes. -/
theorem mixed_pure_ae (n : ℕ) (f : Fin n → T) :
    W n (pureHilbert T f) =ᵐ[P n] fun w ↦ ∏ i, B (f i) (w i) :=
  IsometricChronologicalRows.pure_physical μ J n f

/-- Genuine time and spatial Fubini give the same pure tensor representative. -/
theorem separated_pure_ae (n : ℕ) (f : Fin n → T) :
    separated μ J n (pureHilbert T f) =ᵐ[(TM n).prod (PX n)]
      fun q ↦ ∏ i, B (f i) (q.1 i,q.2 i) := by
  apply (Measure.ae_prod_iff_ae_ae (p := fun q ↦
    separated μ J n (pureHilbert T f) q = ∏ i, B (f i) (q.1 i,q.2 i)) ?_).mpr
  · have hs (i : Fin n) := (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n ↦ TemporalNoise.timeMeasure) i).ae
        (NestedL2Sections.hilbert_sections TemporalNoise.timeMeasure μ J (f i))
    filter_upwards [separated_sections μ J n (pureHilbert T f),
      TemporalTensorRealization.equivalence_pure_ae H n f, ae_all_iff.mpr hs] with a ha hf hsecs
    rw [hf] at ha
    have hs' (i : Fin n) :=
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ μ) i).ae (hsecs i)
    filter_upwards [ha, spatial_pure_ae μ J n (fun i ↦ f i (a i)),
      ae_all_iff.mpr hs'] with x h1 h2 h3
    refine h1.trans (h2.trans ?_)
    exact Finset.prod_congr rfl (fun i _ ↦ (h3 i).symm)
  · apply measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
    apply Finset.measurable_prod
    intro i _
    exact (Lp.stronglyMeasurable (B (f i))).measurable.comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))

/-- Actual pure-tensor density proves separation on EVERY completed temporal tensor. -/
theorem separated_eq_fromTuple (n : ℕ) (u : HilbertPower T n) :
    separated μ J n u = fromTuple μ n (W n u) := by
  have he := continuousLinearMap_ext_pure T (separated μ J n).toContinuousLinearMap
    ((fromTuple μ n).toLinearIsometry.toContinuousLinearMap.comp
      (W n).toContinuousLinearMap) (fun f ↦ by
    apply Lp.ext
    have hs := ((WhiteTupleMeasureSplit.measurePreserving_split μ n).symm
      (WhiteTupleMeasureSplit.split (X := X) n)).quasiMeasurePreserving.ae_eq_comp
        (mixed_pure_ae μ J n f)
    filter_upwards [separated_pure_ae μ J n f, fromTuple_ae μ n (W n (pureHilbert T f)), hs]
      with q h1 h2 h3
    exact h1.trans ((h2.trans h3).symm))
  exact congrArg (fun L ↦ L u) he

end BCCK.IsometricTemporalSeparation

namespace BCCK.IsometricTemporalSeparation
/-- Genuine pointwise Hilbert transport commutes with the actual scalar product reading. -/
private theorem product_equivalence {A X V W : Type*} [MeasurableSpace A] [MeasurableSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ν : Measure A) (μ : Measure X) [SigmaFinite ν] [SigmaFinite μ]
    (F : V ≃ₗᵢ[ℝ] W) (L : W →ₗᵢ[ℝ] Lp ℝ 2 μ) (f : Lp V 2 ν) :
    HilbertFieldRealization.product ν μ L (HilbertLpTransport.equivalence ν F f) =
      HilbertFieldRealization.product ν μ (L.comp F.toLinearIsometry) f := by
  apply congrArg (NestedL2Equivalence.equivalence ν μ)
  apply Lp.ext
  filter_upwards [HilbertFieldRealization.nestedLinear_ae ν μ L
      (HilbertLpTransport.equivalence ν F f),
    HilbertLpTransport.equivalence_ae ν F f,
    HilbertFieldRealization.nestedLinear_ae ν μ (L.comp F.toLinearIsometry) f]
    with a ha hb hc
  exact ha.trans ((congrArg L hb).trans hc.symm)

section Covariance
open PAM.OrderedWienerTensor
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
  (S : ℕ → Set X) (hS : ∀ k, MeasurableSet (S k))
  (hadmS : ∀ k, AdmissibleTests.Admissible μ K ((S k).indicator (fun _ ↦ (1 : ℝ))))
  (hcover : ∀ x, ∀ᶠ k in Filter.atTop, x ∈ S k)
local notation "Base" => SobolevCompletion.Hilbert (AdmissiblePotential.transform μ hK)
local notation "J" => SobolevCompletion.realization (AdmissiblePotential.transform μ hK)
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ
local notation "FE" => FiniteCovarianceTensor.equivalence μ hK S hS hadmS hcover
local notation "TE" => TemporalTensorRealization.equivalence Base

/-- The canonical factorwise J reading is the actual original full covariance reading. -/
theorem separated_eq_covariance (n : ℕ) (h : HilbertPower (TemporalNoise.Space Base) n) :
    separated μ J n h = CovarianceTemporalPhysical.physical μ hK S hS hadmS hcover n h := by
  let L := SobolevCompletion.realization (AdmissiblePotential.transform (PX n)
    (FiniteFactorKernel.measurable_kernel hK n))
  have hmaps : L.comp (FE n).toLinearIsometry = spatial μ J n := by
    apply LinearIsometry.ext
    intro v
    exact FiniteCovarianceTensor.realization_equivalence μ hK S hS hadmS hcover n v
  have he := product_equivalence (TM n) (PX n) (FE n) L (TE n h)
  exact (he.trans (congrArg
    (fun A ↦ HilbertFieldRealization.product (TM n) (PX n) A (TE n h)) hmaps)).symm

/-- A finite-energy original joint test retains its actual signed product potential. -/
theorem physical_ofEnergy_ae (n : ℕ)
    (Φ : (Fin n → ℝ) × (Fin n → X) → ℝ) (hΦ : Measurable Φ)
    (hfin : AdmissibleJointFields.energy (TM n) (PX n)
      (K := FiniteFactorKernel.kernel (K := K) n) Φ < ∞) :
    IsometricChronologicalRows.physical μ J n
      (CovarianceTemporalTensor.ofEnergy μ hK S hS hadmS hcover n Φ hΦ hfin)
      =ᵐ[WhiteHeatChainMeasure.tuple μ n] (fun w ↦ AdmissibleJointFields.physical (PX n)
        (K := FiniteFactorKernel.kernel (K := K) n) Φ
          ((WhiteTupleMeasureSplit.split (X := X) n) w)) := by
  let h := CovarianceTemporalTensor.ofEnergy μ hK S hS hadmS hcover n Φ hΦ hfin
  have he := (separated_eq_fromTuple μ J n h).symm.trans
    ((separated_eq_covariance μ hK S hS hadmS hcover n h).trans
      (CovarianceTemporalPhysical.physical_ofEnergy μ hK S hS hadmS hcover n Φ hΦ hfin))
  have hp := fromTuple_ae μ n (IsometricChronologicalRows.physical μ J n h)
  have hraw := (AdmissibleJointFields.memLp_physical (TM n) (PX n)
    (FiniteFactorKernel.measurable_kernel hK n) hΦ hfin).coeFn_toLp
  have hsep : (fun q : (Fin n → ℝ) × (Fin n → X) ↦
      IsometricChronologicalRows.physical μ J n h (fun i ↦ (q.1 i,q.2 i)))
      =ᵐ[(TM n).prod (PX n)] AdmissibleJointFields.physical (PX n)
        (K := FiniteFactorKernel.kernel (K := K) n) Φ := by
    filter_upwards [hp, hraw] with q hq hr
    exact hq.symm.trans ((congrArg (fun f : Lp ℝ 2 ((TM n).prod (PX n)) ↦ f q) he).trans hr)
  have hh := (WhiteTupleMeasureSplit.measurePreserving_split μ n).quasiMeasurePreserving
    |>.ae_eq_comp hsep
  filter_upwards [hh] with w hw
  exact hw

end Covariance
end BCCK.IsometricTemporalSeparation
