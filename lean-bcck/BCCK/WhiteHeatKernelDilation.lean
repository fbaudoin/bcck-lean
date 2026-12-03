module
public import BCCK.HeatChainDilation
public import BCCK.WhiteTupleDilation
public import BCCK.WhiteHeatKernelSource

/-! # Dilation of the actual factorial-normalized white heat-chaos kernel -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace BCCK.WhiteHeatKernelDilation
variable {X : Type*} [MeasurableSpace X]
  (μ : Measure X) (S : X ≃ᵐ X) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
  (hm : μ = ENNReal.ofReal b • μ.map S)
  (p : ℝ → X → X → ℝ)
  (hscale : ∀ t > 0, ∀ x y, p (a*t) (S x) (S y) = b⁻¹ * p t x y)
  (f : X → ℝ)

local notation "F" => HeatInitialProfile.value μ p f
local notation "G" => HeatInitialProfile.value μ p (f ∘ S)
local notation "d" => Real.sqrt (a*b)

omit [MeasurableSpace X] in
private theorem ordered_mul (v : ℝ → X → ℝ) (c β : ℝ) (n : ℕ)
    (s : Fin (n+1) → ℝ) (y : Fin (n+1) → X) (t : ℝ) (x : X) :
    HeatChaosKernel.ordered p v (c*β) n s y t x =
      c^(n+1) * HeatChaosKernel.ordered p v β n s y t x := by
  classical
  unfold HeatChaosKernel.ordered
  split
  · simp only [HeatChaosKernel.product, mul_pow]
    ring
  · simp

include hb hm hscale in
/-- With the effective coupling, the scalar kernel gains precisely the
normalization lost by the white tuple isometry. -/
theorem kernel (β : ℝ) (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X)
    (w : Fin (n+1) → ℝ × X) :
    WhiteHeatKernelMembership.kernel p G (d*(β*b⁻¹)) n t x w =
      d^(n+1) * WhiteHeatKernelMembership.kernel p F β n (a*t) (S x)
        (WhiteTupleDilation.coordinates S a ha (n+1) w) := by
  unfold WhiteHeatKernelMembership.kernel HeatChaosKernel.kernel
  have h (q : Equiv.Perm (Fin (n+1))) :
      HeatChaosKernel.ordered p G (d*(β*b⁻¹)) n ((fun i ↦ (w i).1) ∘ q)
        ((fun i ↦ (w i).2) ∘ q) t x =
      d^(n+1) * HeatChaosKernel.ordered p F β n
        ((fun i ↦ ((WhiteTupleDilation.coordinates S a ha (n+1) w) i).1) ∘ q)
        ((fun i ↦ ((WhiteTupleDilation.coordinates S a ha (n+1) w) i).2) ∘ q)
        (a*t) (S x) := by
    rw [ordered_mul]
    congr 1
    symm
    exact (WhiteHeatChainRecursion.chain_eq_ordered p F β n
        (fun j ↦ (a*(w (q j)).1,S (w (q j)).2)) (a*t) (S x)).symm.trans
      ((HeatChainDilation.chain μ S a b ha hb hm p hscale f β (n+1) (w ∘ q) t ht x).trans
        (WhiteHeatChainRecursion.chain_eq_ordered p G (β*b⁻¹) n (w ∘ q) t x))
  simp only [h, ← Finset.mul_sum]
  exact mul_left_comm _ _ _

include hb hm in
/-- Pulling the original initial profile back keeps its essential boundedness. -/
theorem memLp_profile (hf : MemLp f ∞ μ) : MemLp (f ∘ S) ∞ μ := by
  have hb₀ : ENNReal.ofReal b ≠ 0 := (ENNReal.ofReal_pos.mpr hb).ne'
  have hmap : μ.map S = (ENNReal.ofReal b)⁻¹ • μ := by
    conv_rhs => rw [hm]
    rw [smul_smul, ENNReal.inv_mul_cancel hb₀ ENNReal.ofReal_ne_top, one_smul]
  have hf' : MemLp f ∞ (μ.map S) := by
    rw [hmap]
    exact hf.smul_measure (ENNReal.inv_ne_top.mpr hb₀)
  exact hf'.comp_of_map S.measurable.aemeasurable

section Tensor
open PAM.OrderedWienerTensor
variable [SigmaFinite μ]
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧ (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r)) (hr : r < 1) (hC : 0 ≤ C)
  (hf : Measurable f) (hfBound : MemLp f ∞ μ)

local notation "E" => SpacetimeNoiseDilation.isometry a ha (RieszNoiseDilation.whiteSpatial μ S b hb hm)
local notation "K" => WhiteHeatKernelSource.kernelTensor μ p hp hn hmass hsym hCK r C hu hr hC
local notation "A" => WhiteHeatKernelSource.kernelTensor_ae μ p hp hn hmass hsym hCK r C hu hr hC
local notation "Q" => WhiteHeatChainMeasure.tuple μ
local notation "W" => WhiteHeatTensor.equivalence μ

include hscale in
/-- The effective white coupling gives equality in the genuine symmetric Hilbert power. -/
theorem tensor (β : ℝ) (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :
    HilbertTensorTransport.symmetricMap E (n+1)
      (K (d*(β*b⁻¹)) (f ∘ S) (hf.comp S.measurable)
        (memLp_profile μ S b hb hm f hfBound) n t ht x) =
    K β f hf hfBound n (a*t) (mul_pos ha ht) (S x) := by
  apply Subtype.ext
  apply (W (n+1)).injective
  change W (n+1) (HilbertTensorTransport.completedMap E (n+1) _) = W (n+1) _
  rw [WhiteTupleDilation.tensor μ S a b ha hb hm]
  have h₁ := WhiteTupleDilation.scalar_ae μ S a b ha hb hm (n+1)
    (W (n+1) (K (d*(β*b⁻¹)) (f ∘ S) (hf.comp S.measurable)
      (memLp_profile μ S b hb hm f hfBound) n t ht x).val)
  let M := WhiteTupleDilation.coordinates S a ha (n+1)
  have hQ : QuasiMeasurePreserving M.symm (Q (n+1)) (Q (n+1)) := by
    refine ⟨M.symm.measurable,?_⟩
    rw [WhiteTupleDilation.map_measure μ S a b ha hm]
    exact Measure.smul_absolutelyContinuous
  have h₂ := hQ.ae_eq_comp (A (d*(β*b⁻¹)) (f ∘ S) (hf.comp S.measurable)
    (memLp_profile μ S b hb hm f hfBound) n t ht x)
  have h₃ := A β f hf hfBound n (a*t) (mul_pos ha ht) (S x)
  apply Lp.ext
  filter_upwards [h₁,h₂,h₃] with w h₁ h₂ h₃
  change (W (n+1) (K (d*(β*b⁻¹)) (f ∘ S) (hf.comp S.measurable)
      (memLp_profile μ S b hb hm f hfBound) n t ht x).val) (M.symm w) =
    WhiteHeatKernelMembership.kernel p G (d*(β*b⁻¹)) n t x (M.symm w) at h₂
  rw [h₁,h₂,h₃]
  have h := kernel μ S a b ha hb hm p hscale f β n t ht x (M.symm w)
  change _ = d^(n+1) * WhiteHeatKernelMembership.kernel p F β n (a*t) (S x)
    (M (M.symm w)) at h
  rw [M.apply_symm_apply] at h
  rw [h, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (Real.sqrt_pos.mpr (mul_pos ha hb)).ne',
    one_pow, one_mul]

end Tensor
end BCCK.WhiteHeatKernelDilation
