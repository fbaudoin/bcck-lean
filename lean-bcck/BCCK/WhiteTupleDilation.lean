module
public import BCCK.WhiteOneSlotDilation
public import BCCK.WhiteSeparatedTensor

/-! # Exact scalar realization of dilation in every original white tensor slot -/

@[expose] public section
open MeasureTheory Filter UniformSpace
open scoped ENNReal
noncomputable section

namespace BCCK.WhiteTupleDilation
open PAM.OrderedWienerTensor
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (S : X ≃ᵐ X) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
  (hm : μ = ENNReal.ofReal b • μ.map S)

local notation "ν" => WhiteHeatChainMeasure.base μ
local notation "V" => WhiteNoiseSpace.Space μ
local notation "M" => WhiteHeatChainMeasure.tuple μ
local notation "J" => RieszNoiseDilation.whiteSpatial μ S b hb hm
local notation "E" => SpacetimeNoiseDilation.isometry a ha J
local notation "C" => WhiteOneSlotDilation.coordinates S a ha
local notation "B" => WhiteProductNoise.equivalence μ
local notation "W" => WhiteHeatTensor.equivalence μ
local notation "k" => ENNReal.ofReal (a*b)

/-- The actual product coordinate dilation on all previous white entries. -/
def coordinates (n : ℕ) : (Fin n → ℝ × X) ≃ᵐ (Fin n → ℝ × X) :=
  MeasurableEquiv.piCongrRight (fun _ ↦ C)

local notation "D" => coordinates S a ha
local notation "Di" => (fun n ↦ MeasurableEquiv.symm (D n))

include hm in
/-- Every actual white tuple factor contributes its full time-space measure factor. -/
theorem map_measure (n : ℕ) :
    Measure.map (Di n) (M n) = k^n • M n :=
  ScaledProductMeasure.tuple ν C k (WhiteOneSlotDilation.map_measure μ S a b ha hm) n

/-- The original tuple classes are transported by the exactly normalized pullback. -/
def scalar (n : ℕ) : Lp ℝ 2 (M n) →ₗᵢ[ℝ] Lp ℝ 2 (M n) :=
  ScaledMeasureL2.isometry (M n) (D n) (k^n) (map_measure μ S a b ha hm n)
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne
    (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos ha hb))))

local notation "L" => scalar μ S a b ha hb hm

/-- The factor in the actual tuple representative is the power of the one-slot factor. -/
theorem scalar_ae (n : ℕ) (f : Lp ℝ 2 (M n)) :
    L n f =ᵐ[M n] fun w ↦ ((Real.sqrt (a*b))⁻¹)^n * f (Di n w) := by
  have h := ScaledMeasureL2.isometry_ae (M n) (D n) (k^n) (map_measure μ S a b ha hm n)
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne
    (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos ha hb)))) f
  have hs (n : ℕ) : Real.sqrt ((a*b)^n) = (Real.sqrt (a*b))^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Real.sqrt_mul (pow_nonneg (mul_nonneg ha.le hb.le) _), ih, pow_succ]
  simpa only [ENNReal.toReal_pow, ENNReal.toReal_ofReal (mul_nonneg ha.le hb.le), hs,
    inv_pow, smul_eq_mul, scalar] using h

/-- The completed tensor map for the actual noise dilation is exactly this spatial readout. -/
theorem tensor (n : ℕ) (f : HilbertPower V n) :
    W n (HilbertTensorTransport.completedMap E n f) = L n (W n f) := by
  let α := (Real.sqrt (a*b))⁻¹
  let L₁ := (W n).toLinearIsometry.toContinuousLinearMap.comp
    (HilbertTensorTransport.completedMap E n).toContinuousLinearMap
  let L₂ := (L n).toContinuousLinearMap.comp (W n).toLinearIsometry.toContinuousLinearMap
  have hQ : QuasiMeasurePreserving (Di n) (M n) (M n) :=
    ⟨MeasurableEquiv.measurable (Di n),by
      rw [map_measure μ S a b ha hm n]
      exact Measure.smul_absolutelyContinuous⟩
  have h : L₁ = L₂ := continuousLinearMap_ext_pure V L₁ L₂ (fun g ↦ by
    change W n (HilbertTensorTransport.completedMap E n (pureHilbert V g)) =
      L n (W n (pureHilbert V g))
    rw [HilbertTensorTransport.completedMap_pure]
    have h₁ := WhiteSeparatedTensor.white_pure_ae μ n (fun i ↦ E (g i))
    have h₂ := hQ.ae_eq_comp (WhiteSeparatedTensor.white_pure_ae μ n g)
    have h₃ := scalar_ae μ S a b ha hb hm n (W n (pureHilbert V g))
    have h₄ (i : Fin n) := (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n ↦ ν) i).ae (WhiteOneSlotDilation.ae_read μ S a b ha hb hm (g i))
    apply Lp.ext
    filter_upwards [h₁,h₂,h₃,ae_all_iff.mpr h₄] with w h₁ h₂ h₃ h₄
    change W n (pureHilbert V (fun i ↦ E (g i))) w =
      L n (W n (pureHilbert V g)) w
    change (W n (pureHilbert V g)) (Di n w) = _ at h₂
    rw [h₁,h₃,h₂]
    change (∏ i : Fin n, B (E (g i)) (w i)) =
      α^n * ∏ i : Fin n, B (g i) ((MeasurableEquiv.symm C) (w i))
    calc
      _ = ∏ i : Fin n, α*B (g i) ((MeasurableEquiv.symm C) (w i)) :=
        Finset.prod_congr rfl (fun i _ ↦ h₄ i)
      _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const]; simp)
  exact congrArg (fun l ↦ l f) h

end BCCK.WhiteTupleDilation
