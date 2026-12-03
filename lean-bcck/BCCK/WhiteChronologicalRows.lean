module

public import BCCK.WhiteChronologicalRange
public import BCCK.GivenChronologicalRows

/-! # Original physical realization of white chronological row values

The spatial/prior-chronological completed tensor is embedded isometrically
into the original scalar product L². Pure factors retain their literal
original spatial and prior-time-space representatives. This is a deterministic
row-value realization, not an identification of a stochastic heat integrand.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
set_option maxHeartbeats 1600000
namespace BCCK.WhiteChronologicalRows
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω Q) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))
local notation "H" => Lp ℝ 2 μ
local notation "K" => GivenChronologicalCreation.Kernel D basis
local notation "P" => WhiteHeatChainMeasure.tuple μ

/-- Positive-order chronological kernels are exactly the genuine physically supported tensors. -/
def supportedEquivalence {n : ℕ} (hn : 0 < n) :
    K n ≃ₗᵢ[ℝ] WhiteTensorChronology.supported μ n where
  toFun f := ⟨f.val, by
    obtain ⟨g, hg⟩ := f.property
    rw [← hg]
    exact WhiteChronologicalRange.completed_supported μ D basis n g⟩
  invFun f := ⟨f.val, WhiteChronologicalRange.exists_completed μ D basis hn f.val f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- The actual prior chronological kernel keeps its original white scalar realization. -/
def prior (n : ℕ) : K n →ₗᵢ[ℝ] Lp ℝ 2 (P n) :=
  (WhiteHeatTensor.equivalence μ n).toLinearIsometry.comp (K n).subtypeₗᵢ

/-- The original completed spatial/prior value has its actual scalar product realization. -/
def value (n : ℕ) : GivenChronologicalRows.Value D basis n →ₗᵢ[ℝ]
    Lp ℝ 2 (μ.prod (P n)) :=
  (ProductL2Tensor.equivalence μ (P n)).toLinearIsometry.comp
    (PAM.CompletedTensorMap.map LinearIsometry.id (prior μ D basis n))

/-- On every actual original pure pair, the construction retains both factors. -/
theorem value_tmul (n : ℕ) (v : H) (h : K n) :
    value μ D basis n ((v ⊗ₜ[ℝ] h : H ⊗[ℝ] K n) : GivenChronologicalRows.Value D basis n) =
      PAM.L2Fubini.row μ (P n) (prior μ D basis n h) v := by
  unfold value
  simp only [LinearIsometry.coe_comp, Function.comp_apply]
  rw [PAM.CompletedTensorMap.map_tmul]
  exact ProductL2Tensor.equivalence_tmul μ (P n) v _

/-- Literal original spatial/prior scalar product, with no physical point-vector assumption. -/
theorem value_tmul_ae (n : ℕ) (v : H) (h : K n) :
    value μ D basis n ((v ⊗ₜ[ℝ] h : H ⊗[ℝ] K n) : GivenChronologicalRows.Value D basis n) =ᵐ[μ.prod (P n)]
      (fun q ↦ v q.1 * WhiteHeatTensor.equivalence μ n h.val q.2) := by
  rw [value_tmul]
  exact PAM.L2Fubini.row_ae_eq μ (P n) (prior μ D basis n h) v

end BCCK.WhiteChronologicalRows
