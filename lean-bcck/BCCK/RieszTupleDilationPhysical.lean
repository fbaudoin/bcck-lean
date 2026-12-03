module
public import BCCK.RieszSpatialDilationPhysical
public import BCCK.FiniteRieszTensor
public import BCCK.ScaledProductMeasure

/-! # Scalar dilation readout of all original finite spatial Riesz tensor powers -/

@[expose] public section
open MeasureTheory Filter UniformSpace
open scoped ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.RieszTupleDilationPhysical
open PAM.OrderedWienerTensor
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (S : X ≃ᵐ X) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
  (hm : μ = ENNReal.ofReal b • μ.map S)
  (p : ℝ → X → X → ℝ) (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hs : ∀ t > 0, ∀ x y, p (a*t) (S x) (S y) = b⁻¹ * p t x y)
  (γ : ℝ)

local notation "H" => SobolevCompletion.Hilbert (AdmissiblePotential.transform μ (RieszKernel.measurable γ p hp))
local notation "U" => RieszNoiseDilation.spatial μ S a b ha hb hm p hp hs γ
local notation "B" => RieszNoiseDilation.whiteSpatial μ S b hb hm
local notation "J" => AdmissiblePotential.transform μ (RieszKernel.measurable γ p hp)
local notation "R" => SobolevCompletion.realization J
local notation "P" => FiniteProductL2Tensor.tupleMeasure μ
local notation "W" => FiniteRieszTensor.physical μ p hp γ
local notation "bM" => ENNReal.ofReal b

def coordinates (n : ℕ) : (Fin n → X) ≃ᵐ (Fin n → X) :=
  MeasurableEquiv.piCongrRight (fun _ ↦ S)

local notation "D" => coordinates S

include hm in
theorem map_measure (n : ℕ) : (P n).map (D n).symm = bM^n • P n :=
  ScaledProductMeasure.tuple μ S bM (MeasuredHeatDilation.inverse_map μ S b hm) n

def scalar (n : ℕ) : Lp ℝ 2 (P n) →ₗᵢ[ℝ] Lp ℝ 2 (P n) :=
  ScaledMeasureL2.isometry (P n) (D n) (bM^n) (map_measure μ S b hm n)
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne
    (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hb).ne')

local notation "L" => scalar μ S b hb hm

theorem scalar_ae (n : ℕ) (h : Lp ℝ 2 (P n)) :
    L n h =ᵐ[P n] fun y ↦ (Real.sqrt b)⁻¹^n * h ((D n).symm y) := by
  have hh := ScaledMeasureL2.isometry_ae (P n) (D n) (bM^n) (map_measure μ S b hm n)
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hb).ne') h
  have ht (n : ℕ) : Real.sqrt (b^n) = (Real.sqrt b)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hb.le _), ih, pow_succ]
  simpa only [scalar, ENNReal.toReal_pow, ENNReal.toReal_ofReal hb.le, ht,
    inv_pow, smul_eq_mul] using hh

private theorem pure_ae (n : ℕ) (g : Fin n → H) :
    W n (pureHilbert H g) =ᵐ[P n] fun x ↦ ∏ i, R (g i) (x i) := by
  change (FiniteProductL2Tensor.equivalence μ n)
    (HilbertTensorTransport.completedMap R n (pureHilbert H g)) =ᵐ[P n] _
  rw [HilbertTensorTransport.completedMap_pure]
  exact FiniteProductL2Tensor.equivalence_pure_ae μ n _

/-- The actual completed Riesz transport is normalized scalar dilation in its physical readout. -/
theorem tensor (n : ℕ) (f : HilbertPower H n) :
    W n (HilbertTensorTransport.completedMap U n f) = L n (W n f) := by
  let A := (W n).toContinuousLinearMap.comp
    (HilbertTensorTransport.completedMap U n).toContinuousLinearMap
  let C := (L n).toContinuousLinearMap.comp (W n).toContinuousLinearMap
  have hQ : QuasiMeasurePreserving (D n).symm (P n) (P n) := ⟨(D n).symm.measurable,by
    rw [map_measure μ S b hm n]
    exact Measure.smul_absolutelyContinuous⟩
  have hh := continuousLinearMap_ext_pure H A C (fun g ↦ by
    change W n (HilbertTensorTransport.completedMap U n (pureHilbert H g)) =
      L n (W n (pureHilbert H g))
    let Q : H →ₗᵢ[ℝ] H := U
    change W n (HilbertTensorTransport.completedMap Q n (pureHilbert H g)) =
      L n (W n (pureHilbert H g))
    rw [HilbertTensorTransport.completedMap_pure]
    have h₁ := pure_ae μ p hp γ n (fun i ↦ U (g i))
    have h₂ := hQ.ae_eq_comp (pure_ae μ p hp γ n g)
    have h₃ := scalar_ae μ S b hb hm n (W n (pureHilbert H g))
    have h₄ (i : Fin n) := (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ μ) i).ae
      (RieszNoiseDilation.whiteSpatial_ae μ S b hb hm (R (g i)))
    apply Lp.ext
    filter_upwards [h₁,h₂,h₃,ae_all_iff.mpr h₄] with x h₁ h₂ h₃ h₄
    change (W n (pureHilbert H g)) ((D n).symm x) = _ at h₂
    change W n (pureHilbert H (fun i ↦ U (g i))) x = L n (W n (pureHilbert H g)) x
    rw [h₁,h₃,h₂]
    have h (i : Fin n) : R (U (g i)) (x i) = (Real.sqrt b)⁻¹ * R (g i) (S.symm (x i)) := by
      rw [RieszSpatialDilationPhysical.commute μ S a b ha hb hm p hp hs γ]
      exact h₄ i
    change (∏ i : Fin n, R (U (g i)) (x i)) =
      (Real.sqrt b)⁻¹^n * ∏ i : Fin n, R (g i) (S.symm (x i))
    calc
      _ = ∏ i : Fin n, (Real.sqrt b)⁻¹ * R (g i) (S.symm (x i)) :=
        Finset.prod_congr rfl (fun i _ ↦ h i)
      _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const]; simp)
  exact congrArg (fun l ↦ l f) hh

theorem tensor_ae (n : ℕ) (f : HilbertPower H n) :
    W n (HilbertTensorTransport.completedMap U n f) =ᵐ[P n]
      fun x ↦ (Real.sqrt b)⁻¹^n * W n f ((D n).symm x) := by
  rw [tensor μ S a b ha hb hm p hp hs γ n f]
  exact scalar_ae μ S b hb hm n (W n f)

end BCCK.RieszTupleDilationPhysical
