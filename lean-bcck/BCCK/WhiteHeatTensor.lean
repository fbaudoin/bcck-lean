module

public import BCCK.WhiteHeatKernelMembership

/-! # Genuine original white tensor classes of physical scalar kernels

The actual original H0/product-L² equivalence and finite Hilbert tensor
transport are onto. Every represented raw scalar kernel retains its literal
original product representative, norm and simultaneous slot symmetries.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
namespace BCCK.WhiteHeatTensor
open PAM.OrderedWienerTensor
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
local notation "T" => WhiteNoiseSpace.Space μ
local notation "P" => WhiteHeatChainMeasure.tuple μ
local notation "W" => WhiteProductNoise.equivalence μ

/-- The actual original white H0 tensor power is onto the original scalar tuple-L². -/
def equivalence (k : ℕ) : HilbertPower T k ≃ₗᵢ[ℝ] Lp ℝ 2 (P k) :=
  (HilbertTensorTransport.completedEquivalence W k).trans
    (FiniteProductL2Tensor.equivalence (WhiteHeatChainMeasure.base μ) k)

/-- Actual original tensor of any genuinely product-L² scalar field. -/
def ofMemLp (k : ℕ) (F : (Fin k → ℝ × X) → ℝ) (hF : MemLp F 2 (P k)) : HilbertPower T k :=
  (equivalence μ k).symm (hF.toLp F)

/-- Exact original product class, not merely a law or energy surrogate. -/
theorem equivalence_ofMemLp (k : ℕ) (F : (Fin k → ℝ × X) → ℝ) (hF : MemLp F 2 (P k)) :
    equivalence μ k (ofMemLp μ k F hF) = hF.toLp F :=
  (equivalence μ k).apply_symm_apply _

/-- Literal original raw representative almost everywhere on the original finite product. -/
theorem ofMemLp_ae (k : ℕ) (F : (Fin k → ℝ × X) → ℝ) (hF : MemLp F 2 (P k)) :
    equivalence μ k (ofMemLp μ k F hF) =ᵐ[P k] F := by
  rw [equivalence_ofMemLp]
  exact hF.coeFn_toLp

/-- Exact inherited source tensor norm is the original scalar squared integral. -/
theorem norm_ofMemLp_sq (k : ℕ) (F : (Fin k → ℝ × X) → ℝ) (hF : MemLp F 2 (P k)) :
    ‖ofMemLp μ k F hF‖ ^ 2 = ∫ w, F w ^ 2 ∂P k := by
  rw [ofMemLp, (equivalence μ k).symm.norm_map, ← real_inner_self_eq_norm_sq,
    PAM.L2Pairing.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp] with w hw
  rw [hw, pow_two]

/-- Original white tensor slot permutations give exactly original scalar coordinate pullback. -/
theorem equivalence_permute {k : ℕ} (q : Equiv.Perm (Fin k)) (f : HilbertPower T k) :
    equivalence μ k (permute T q f) =
      FiniteProductL2Tensor.permutation (WhiteHeatChainMeasure.base μ) q (equivalence μ k f) := by
  change FiniteProductL2Tensor.equivalence (WhiteHeatChainMeasure.base μ) k
    (HilbertTensorTransport.completedMap (W).toLinearIsometry k (permute T q f)) = _
  rw [HilbertTensorTransport.completedMap_permute]
  erw [FiniteProductL2Tensor.equivalence_permute]
  rfl

/-- Literal scalar slot symmetry gives true membership in the original fixed-point tensor subspace. -/
theorem symmetric_ofMemLp (k : ℕ) (F : (Fin k → ℝ × X) → ℝ) (hF : MemLp F 2 (P k))
    (hSym : ∀ q : Equiv.Perm (Fin k), ∀ w, F (w ∘ q) = F w) :
    ofMemLp μ k F hF ∈ symmetricSubmodule T k := by
  intro q
  apply (equivalence μ k).injective
  rw [equivalence_permute, equivalence_ofMemLp]
  apply Lp.ext
  have hp := FiniteProductL2Tensor.measurePreserving_permutation (WhiteHeatChainMeasure.base μ) q
  filter_upwards [Lp.coeFn_compMeasurePreserving (hF.toLp F) hp,
    hp.quasiMeasurePreserving.ae_eq_comp hF.coeFn_toLp, hF.coeFn_toLp] with w hw hc hf
  change FiniteProductL2Tensor.permutation (WhiteHeatChainMeasure.base μ) q (hF.toLp F) w = _ at hw
  calc
    _ = hF.toLp F (FiniteProductL2Tensor.coordinatePermutation q w) := hw
    _ = F (w ∘ q.symm) := by
      simpa only [Function.comp_apply, FiniteProductL2Tensor.coordinatePermutation_apply] using hc
    _ = F w := hSym q.symm w
    _ = hF.toLp F w := hf.symm

end BCCK.WhiteHeatTensor
