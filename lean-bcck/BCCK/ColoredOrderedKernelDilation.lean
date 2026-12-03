module
public import BCCK.RieszTuplePotentialDilation
public import BCCK.SpacetimeTupleDilation
public import BCCK.ColoredCouplingDilation
public import BCCK.ColoredHeatTensorProperties
public import BCCK.WhiteHeatKernelDilation

/-! # Exact transport of the original ordered colored source tensors -/

@[expose] public section
open MeasureTheory Filter UniformSpace
open scoped ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ColoredOrderedKernelDilation
open PAM.OrderedWienerTensor
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (S : X ≃ᵐ X) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
  (hm : μ = ENNReal.ofReal b • μ.map S)
  (p : ℝ → X → X → ℝ)
  (hs : ∀ t > 0, ∀ x y, p (a*t) (S x) (S y) = b⁻¹ * p t x y)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧ (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2*γ < r) (hC : 0 ≤ C) (hD : 0 < 1+2*γ-r)
  (f : X → ℝ) (hf : Measurable f) (hfBound : MemLp f ∞ μ)

local notation "Sob" => RieszSobolev.Sobolev μ γ p hp
local notation "J" => RieszNoiseDilation.spatial μ S a b ha hb hm p hp hs γ
local notation "E" => SpacetimeNoiseDilation.isometry a ha J
local notation "A" => (Real.sqrt a * Real.sqrt b * a^γ)
local notation "G" => (f ∘ S)
local notation "hG" => (hf.comp S.measurable)
local notation "hgBound" => (WhiteHeatKernelDilation.memLp_profile μ S b hb hm f hfBound)
local notation "K" => ColoredHeatTensor.tensor μ p hp hn hmass hsym hCK r C hu γ hγ hγr hC hD
local notation "Raw" => ColoredHeatTensor.raw μ p
local notation "RP" => ColoredHeatTensorProperties.read μ p hp hn hmass hsym hCK r C hu γ hγ hγr
local notation "Sct" => ColoredHeatTensorProperties.tensor_sections μ p hp hn hmass hsym hCK r C hu γ hγ hγr hC hD
local notation "R" => TemporalTensorRealization.equivalence Sob
local notation "F" => FiniteRieszTensor.equivalence μ p hp hn hmass r C hu hsym hCK γ hγ hγr
local notation "W" => FiniteRieszTensor.physical μ p hp γ
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ
local notation "D₁" => SpacetimeTupleDilation.coordinates a ha
local notation "D₂" => RieszTupleDilationPhysical.coordinates S

set_option maxHeartbeats 1250000 in
/-- The same completed ordered Riesz tensor appears after exact normalized noise transport. -/
theorem tensor (β : ℝ) (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :
    HilbertTensorTransport.completedMap E n
      (K G hG hgBound (A*(β*b⁻¹)) n t ht x) =
    K f hf hfBound β n (a*t) (mul_pos ha ht) (S x) := by
  let k := K G hG hgBound (A*(β*b⁻¹)) n t ht x
  let l := K f hf hfBound β n (a*t) (mul_pos ha ht) (S x)
  let e := F n
  let T := D₁ n
  let Z := D₂ n
  let ad := fun y : Fin n → ℝ ↦ R n k (T.symm y)
  have hQ : QuasiMeasurePreserving T.symm (TM n) (TM n) := ⟨T.symm.measurable,by
    rw [SpacetimeTupleDilation.map_measure a ha n]
    exact Measure.smul_absolutelyContinuous⟩
  have hBase := SpacetimeTupleDilation.tensor_ae a ha J n k
  have hLeft := HilbertLpTransport.equivalence_ae (TM n) e
    (R n (HilbertTensorTransport.completedMap E n k))
  have hOld := hQ.ae (Sct G hG hgBound (A*(β*b⁻¹)) n t ht x)
  have hOldRead := hQ.ae (HilbertLpTransport.equivalence_ae (TM n) e (R n k))
  have hNew := Sct f hf hfBound β n (a*t) (mul_pos ha ht) (S x)
  apply (RP n).injective
  apply Lp.ext
  filter_upwards [hBase,hLeft,hOld,hOldRead,hNew] with u hBase hLeft hOld hOldRead hNew
  obtain ⟨hfOld,hfOldEq⟩ := hOld
  obtain ⟨hfNew,hfNewEq⟩ := hNew
  let f₁ := (⟨fun z ↦ Raw G (A*(β*b⁻¹)) n t x (T.symm u,z),hfOld⟩ :
    FiniteRieszTensor.TestSpace μ p hp γ n)
  let f₂ := (⟨fun z ↦ Raw f β n (a*t) (S x) (u,z),hfNew⟩ :
    FiniteRieszTensor.TestSpace μ p hp γ n)
  let hK := FiniteFactorKernel.measurable_kernel (RieszKernel.measurable γ p hp) n
  let Q := AdmissiblePotential.transform (PX n) hK
  change RP n k (T.symm u) = e (ad u) at hOldRead
  change RP n k (T.symm u) = SobolevCompletion.embed Q f₁ at hfOldEq
  change RP n l u = SobolevCompletion.embed Q f₂ at hfNewEq
  change RP n (HilbertTensorTransport.completedMap E n k) u = RP n l u
  change RP n (HilbertTensorTransport.completedMap E n k) u =
    e (R n (HilbertTensorTransport.completedMap E n k) u) at hLeft
  change R n (HilbertTensorTransport.completedMap E n k) u =
    (Real.sqrt a)⁻¹^n • HilbertTensorTransport.completedMap J n (ad u) at hBase
  rw [hLeft,hBase,map_smul,hfNewEq]
  apply (SobolevCompletion.realization Q).injective
  rw [map_smul, FiniteRieszTensor.realization_equivalence, SobolevCompletion.realization_embed]
  have hOldPhys : W n (ad u) = Q f₁ := by
    rw [← FiniteRieszTensor.realization_equivalence μ p hp hn hmass r C hu hsym hCK γ hγ hγr]
    rw [show e (ad u) = SobolevCompletion.embed Q f₁ from hOldRead.symm.trans hfOldEq]
    exact SobolevCompletion.realization_embed Q f₁
  have hW := RieszTupleDilationPhysical.tensor_ae μ S a b ha hb hm p hp hs γ n (ad u)
  have hZ : QuasiMeasurePreserving Z.symm (PX n) (PX n) := ⟨Z.symm.measurable,by
    rw [RieszTupleDilationPhysical.map_measure μ S b hm n]
    exact Measure.smul_absolutelyContinuous⟩
  have h₁ := Lp.coeFn_smul ((Real.sqrt a)⁻¹^n)
    (W n (HilbertTensorTransport.completedMap J n (ad u)))
  have h₂ := hZ.ae_eq_comp (AdmissiblePotential.transform_ae_eq (PX n) hK f₁)
  have h₃ := AdmissiblePotential.transform_ae_eq (PX n) hK f₂
  apply Lp.ext
  filter_upwards [h₁,hW,h₂,h₃] with y h₁ hW h₂ h₃
  change (Q f₁) (Z.symm y) = _ at h₂
  change _ = (Real.sqrt b)⁻¹^n * W n (ad u) (Z.symm y) at hW
  rw [h₁,Pi.smul_apply,hW,hOldPhys,h₂,h₃,smul_eq_mul]
  have hInv : (f₂ : (Fin n → X) → ℝ) = A⁻¹^n • ((f₁ : (Fin n → X) → ℝ) ∘ Z.symm) := by
    funext z
    have h := ColoredCouplingDilation.raw μ S a b ha hb hm p hs f A β n t ht x
      (T.symm u) (Z.symm z)
    change (f₁ : (Fin n → X) → ℝ) (Z.symm z) =
      A^n * Raw f β n (a*t) (S x) (T (T.symm u),Z (Z.symm z)) at h
    rw [T.apply_symm_apply,Z.apply_symm_apply] at h
    change _ = A⁻¹^n * (f₁ : (Fin n → X) → ℝ) (Z.symm z)
    rw [h, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ (mul_pos (mul_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb))
        (Real.rpow_pos_of_pos ha γ)).ne', one_pow, one_mul]
  have hP := RieszTuplePotentialDilation.potential μ S a b ha hb hm p hp hs γ n f₁ f₁.property.1 (Z.symm y)
  rw [Z.apply_symm_apply] at hP
  change _ = AdmissiblePotential.potential (PX n) _ (f₂ : (Fin n → X) → ℝ) y
  rw [hInv,AdmissiblePotential.potential_smul,Pi.smul_apply,hP,smul_eq_mul]
  have hfactor : A⁻¹^n * (a^γ)^n = (Real.sqrt a)⁻¹^n * (Real.sqrt b)⁻¹^n := by
    rw [← mul_pow,← mul_pow]
    congr 1
    rw [mul_inv, mul_inv, mul_assoc, inv_mul_cancel₀
      (Real.rpow_pos_of_pos ha γ).ne', mul_one]
  rw [← mul_assoc (A⁻¹^n),hfactor,mul_assoc]
  rfl

end BCCK.ColoredOrderedKernelDilation
