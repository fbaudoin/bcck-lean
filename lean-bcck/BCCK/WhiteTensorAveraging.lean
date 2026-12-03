module

public import BCCK.WhiteHeatKernelSource

/-! # Literal original scalar and white Hilbert-tensor symmetrization

The completed tensor average is identified with the original factorial-normalized
finite scalar slot average by actual representatives, not an assumed kernel map.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
namespace BCCK.WhiteTensorAveraging
open PAM.OrderedWienerTensor
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
local notation "T" => WhiteNoiseSpace.Space μ
local notation "P" => WhiteHeatChainMeasure.tuple μ
local notation "E" => WhiteHeatTensor.equivalence μ

/-- Literal original factorial-normalized scalar slot average. -/
def scalarAverage (k : ℕ) (F : (Fin k → ℝ × X) → ℝ) (w : Fin k → ℝ × X) : ℝ :=
  ((k.factorial : ℝ)⁻¹) * ∑ q : Equiv.Perm (Fin k), F (w ∘ q)

/-- The original tuple-L² permutation, with its measure fixed before applying it to a class. -/
def permutation {k : ℕ} (q : Equiv.Perm (Fin k)) : Lp ℝ 2 (P k) →ₗᵢ[ℝ] Lp ℝ 2 (P k) :=
  FiniteProductL2Tensor.permutation (WhiteHeatChainMeasure.base μ) q

/-- The actual completed tensor average gives the original product-L² permutation average. -/
theorem equivalence_average (k : ℕ) (f : HilbertPower T k) :
    E k (average T k f) = (k.factorial : ℝ)⁻¹ •
      ∑ q : Equiv.Perm (Fin k), permutation μ q (E k f) := by
  classical
  unfold PAM.OrderedWienerTensor.average
  simp only [smul_apply, sum_apply, LinearIsometry.coe_toContinuousLinearMap, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  exact WhiteHeatTensor.equivalence_permute μ q f

/-- The actual finite permutation operator retains any given original scalar representative. -/
theorem permutation_ae (k : ℕ) (q : Equiv.Perm (Fin k)) (f : HilbertPower T k)
    (F : (Fin k → ℝ × X) → ℝ) (hF : E k f =ᵐ[P k] F) :
    permutation μ q (E k f) =ᵐ[P k]
      (fun w ↦ F (w ∘ q.symm)) := by
  have hm := FiniteProductL2Tensor.measurePreserving_permutation (WhiteHeatChainMeasure.base μ) q
  filter_upwards [Lp.coeFn_compMeasurePreserving (E k f) hm,
    hm.quasiMeasurePreserving.ae_eq_comp hF] with w hw hf
  change permutation μ q (E k f) w = _ at hw
  exact hw.trans (by simpa only [Function.comp_apply,
    FiniteProductL2Tensor.coordinatePermutation_apply] using hf)

/-- Every completed original tensor average has the literal 1/k! original scalar average representative. -/
theorem average_ae (k : ℕ) (f : HilbertPower T k) (F : (Fin k → ℝ × X) → ℝ)
    (hF : E k f =ᵐ[P k] F) : E k (average T k f) =ᵐ[P k] scalarAverage k F := by
  classical
  rw [equivalence_average]
  let a (q : Equiv.Perm (Fin k)) := permutation μ q (E k f)
  have ha : ∀ᵐ w ∂P k, ∀ q : Equiv.Perm (Fin k), a q w = F (w ∘ q.symm) :=
    ae_all_iff.mpr (fun q ↦ permutation_ae μ k q f F hF)
  filter_upwards [Lp.coeFn_smul ((k.factorial : ℝ)⁻¹) (∑ q, a q),
    Lp.coeFn_fun_finsetSum Finset.univ a, ha] with w hsm hsum ha
  rw [hsm]
  change (k.factorial : ℝ)⁻¹ * ((∑ q, a q) w) = _
  rw [hsum]
  rw [Finset.sum_congr rfl (fun q _ ↦ ha q)]
  unfold scalarAverage
  congr 1
  let e : Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin k) :=
    ⟨fun q ↦ q.symm, fun q ↦ q.symm, fun q ↦ q.symm_symm, fun q ↦ q.symm_symm⟩
  exact Equiv.sum_comp e (fun q ↦ F (w ∘ q))

/-- Actual original scalar representative equality recovers the precise completed tensor average. -/
theorem eq_average_of_ae (k : ℕ) (f g : HilbertPower T k) (F : (Fin k → ℝ × X) → ℝ)
    (hf : E k f =ᵐ[P k] F) (hg : E k g =ᵐ[P k] scalarAverage k F) :
    g = average T k f := by
  apply (E k).injective
  apply Lp.ext
  exact hg.trans (average_ae μ k f F hf).symm

namespace Source
variable (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧ (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r))
  (hr : r < 1) (hC : 0 ≤ C) (β : ℝ)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)

/-- The actual source symmetric heat tensor is exactly the original 1/k! tensor average of its ordered chain. -/
theorem kernel_eq_average_ordered (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :
    (WhiteHeatKernelSource.kernelTensor μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb n t ht x).val =
      average T (n + 1)
        (WhiteHeatKernelSource.orderedTensor μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb n t ht x) := by
  have ho := WhiteHeatKernelSource.orderedTensor_ae μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb n t ht x
  have hk := WhiteHeatKernelSource.kernelTensor_ae μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb n t ht x
  have he : WhiteHeatKernelMembership.kernel p (HeatInitialProfile.value μ p u₀) β n t x =
      scalarAverage (n + 1)
        (WhiteHeatKernelMembership.ordered p (HeatInitialProfile.value μ p u₀) β n t x) := by
    funext w
    rfl
  rw [he] at hk
  exact eq_average_of_ae μ (n + 1) _ _ _ ho hk

end Source
end BCCK.WhiteTensorAveraging
