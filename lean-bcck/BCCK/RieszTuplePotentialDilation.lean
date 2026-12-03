module
public import BCCK.RieszTupleDilationPhysical
public import BCCK.HeatChainDilation

/-! # Exact dilation of the literal signed joint Riesz potential -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace BCCK.RieszTuplePotentialDilation
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (S : X ≃ᵐ X) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
  (hm : μ = ENNReal.ofReal b • μ.map S)
  (p : ℝ → X → X → ℝ) (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hs : ∀ t > 0, ∀ x y, p (a*t) (S x) (S y) = b⁻¹ * p t x y)
  (γ : ℝ)

local notation "P" => FiniteProductL2Tensor.tupleMeasure μ
local notation "D" => RieszTupleDilationPhysical.coordinates S
local notation "RK" => RieszKernel.kernel γ p
local notation "hK" => RieszKernel.measurable γ p hp
local notation "FK" => (fun n ↦ FiniteFactorKernel.kernel (K := RK) n)
local notation "m" => ENNReal.ofReal b
local notation "c" => ENNReal.ofReal (a^γ*b⁻¹)

include hm in
theorem measure (n : ℕ) : P n = m^n • (P n).map (D n) := by
  have h := congrArg (Measure.map (D n)) (RieszTupleDilationPhysical.map_measure μ S b hm n)
  rw [Measure.map_smul (hf := (D n).measurable.aemeasurable),
    Measure.map_map (D n).measurable (D n).symm.measurable,
    MeasurableEquiv.self_comp_symm, Measure.map_id] at h
  exact h

include hp ha hb hs in
private theorem factors (n : ℕ) (x y : Fin n → X) :
    FK n (D n x) (D n y) = c^n * FK n x y := by
  simp only [FiniteFactorKernel.kernel_product]
  change (∏ i : Fin n, RK (S (x i)) (S (y i))) = _
  simp_rw [HeatDilationRiesz.kernel_dilated p hp S S.measurable a b ha hb hs γ]
  rw [Finset.prod_mul_distrib,Finset.prod_const]
  simp

include hm ha hb hp hs in
/-- Pullback of every literal signed spatial tuple potential has the product coefficient. -/
theorem potential (n : ℕ) (f : (Fin n → X) → ℝ) (hf : Measurable f) (x : Fin n → X) :
    AdmissiblePotential.potential (P n) (FK n) (f ∘ (D n).symm) (D n x) =
      (a^γ)^n * AdmissiblePotential.potential (P n) (FK n) f x := by
  have h := AdmissibleCovarianceDilation.potential (P n) (D n) (m^n) (measure μ S b hm n)
    (FK n) (FiniteFactorKernel.measurable_kernel hK n) (c^n)
    (factors S a b ha hb p hp hs γ n) f hf x
  rw [← mul_pow, ENNReal.toReal_pow, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hb.le,
    ENNReal.toReal_ofReal (mul_pos (Real.rpow_pos_of_pos ha γ) (inv_pos.mpr hb)).le] at h
  convert h using 1
  congr 2
  field_simp [hb.ne']

end BCCK.RieszTuplePotentialDilation
