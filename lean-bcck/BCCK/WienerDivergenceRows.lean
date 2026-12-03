module
public import BCCK.WienerDivergenceCreation
public import PAM.CompletedTensorMap

/-! # Actual divergence of all completed homogeneous original Gaussian rows

The genuine completed Hilbert-vector/symmetric-kernel coefficient space has
independent bounded field and creation maps. Actual finite-chaos creation and
the proved closedness of divergence extend the graph identity to EVERY
completed coefficient; no stochastic intertwining or domain premise is supplied.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.WienerDivergenceRows
open PAM.OrderedWienerTensor FiniteWienerPolynomials
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "T" => TemporalNoise.Space H

/-- Actual completed deterministic-vector/original symmetric-chaos coefficients. -/
abbrev Rows (n : ℕ) := Completion (T ⊗[ℝ] SymmetricPower T n)

local instance tensorBoundedSMul (n : ℕ) : IsBoundedSMul ℝ (T ⊗[ℝ] SymmetricPower T n) :=
  NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := T ⊗[ℝ] SymmetricPower T n)

local instance rowsNormedSpace (n : ℕ) : NormedSpace ℝ (Rows (H := H) n) :=
  Completion.instNormedSpace ℝ (T ⊗[ℝ] SymmetricPower T n)

/-- Genuine isometric original tensor insertion before full source symmetrization. -/
def tensor (n : ℕ) : Rows (H := H) n →ₗᵢ[ℝ] HilbertPower T (n + 1) :=
  (WienerTailSymmetry.split T n).symm.toLinearIsometry.comp
    (PAM.CompletedTensorMap.map LinearIsometry.id (symmetricSubmodule T n).subtypeₗᵢ)

omit [CompleteSpace H] in
/-- The actual tensor insertion retains its original pure factors. -/
theorem tensor_tmul (n : ℕ) (h : T) (g : SymmetricPower T n) :
    tensor (H := H) n ((h ⊗ₜ[ℝ] g : T ⊗[ℝ] SymmetricPower T n) : Rows (H := H) n) =
      WienerDivergenceCreation.prepend (H := H) n h g := by
  change (WienerTailSymmetry.split T n).symm
    (PAM.CompletedTensorMap.map LinearIsometry.id (symmetricSubmodule T n).subtypeₗᵢ
      ((h ⊗ₜ[ℝ] g : T ⊗[ℝ] SymmetricPower T n) : Rows (H := H) n)) = _
  rw [PAM.CompletedTensorMap.map_tmul]
  rfl

/-- Actual original Hilbert-vector-valued random field of an arbitrary completed coefficient. -/
def field (n : ℕ) : Rows (H := H) n →L[ℝ] Lp T 2 P :=
  (PAM.ScalarTensorLp.realize P).toContinuousLinearMap.comp
    (TensorProduct.mapL (ContinuousLinearMap.id ℝ T)
      (HilbertWienerTransport.integral D basis n)).completion

/-- Actual original all-W scalar creation observable of an arbitrary completed coefficient. -/
def output (n : ℕ) : Rows (H := H) n →L[ℝ] NoiseL2 D :=
  (gradeIntegral D basis (n + 1)).comp
    ((HilbertSymmetrization.projection T (n + 1)).comp (tensor (H := H) n).toContinuousLinearMap)

/-- Pure coefficients retain their literal actual original random Hilbert row. -/
theorem field_tmul (n : ℕ) (h : T) (g : SymmetricPower T n) :
    field D basis n ((h ⊗ₜ[ℝ] g : T ⊗[ℝ] SymmetricPower T n) : Rows (H := H) n) =
      PAM.ScalarTensorLp.row P h (HilbertWienerTransport.integral D basis n g) := by
  change PAM.ScalarTensorLp.realize P
    ((TensorProduct.mapL (ContinuousLinearMap.id ℝ T)
      (HilbertWienerTransport.integral D basis n)).completion
        ((h ⊗ₜ[ℝ] g : T ⊗[ℝ] SymmetricPower T n) : Rows (H := H) n)) = _
  rw [ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_tmul,
    ContinuousLinearMap.id_apply, PAM.ScalarTensorLp.realize_tmul]

/-- Actual scalar output of a pure row is its genuine next-order original creation. -/
theorem output_tmul (n : ℕ) (h : T) (g : SymmetricPower T n) :
    output D basis n ((h ⊗ₜ[ℝ] g : T ⊗[ℝ] SymmetricPower T n) : Rows (H := H) n) =
      WienerDivergenceCreation.creation D basis n h g := by
  change gradeIntegral D basis (n + 1)
    (HilbertSymmetrization.projection T (n + 1) (tensor (H := H) n _)) = _
  rw [tensor_tmul]
  rfl

/-- EVERY completed homogeneous row lies in the ACTUAL original divergence graph. -/
theorem mem_graph (n : ℕ) (c : Rows (H := H) n) :
    (field D basis n c, output D basis n c) ∈ (GaussianDivergence.divergence D basis).graph := by
  have hc : IsClosed {c : Rows (H := H) n |
      (field D basis n c, output D basis n c) ∈ (GaussianDivergence.divergence D basis).graph} :=
    (GaussianDivergence.divergence_isClosed D basis).preimage
      ((field D basis n).continuous.prodMk (output D basis n).continuous)
  refine Completion.induction_on c hc ?_
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul h g =>
    rw [field_tmul, output_tmul]
    obtain ⟨hu, he⟩ := WienerDivergenceCreation.divergence_row D basis n h g
    exact (LinearPMap.mem_graph_iff _).mpr ⟨⟨_, hu⟩, rfl, he⟩
  | add x y hx hy =>
    simpa only [Completion.coe_add, map_add, Prod.mk_add_mk] using
      (GaussianDivergence.divergence D basis).graph.add_mem hx hy

/-- Actual domain membership and actual scalar creation value, for every completed coefficient. -/
theorem divergence_field (n : ℕ) (c : Rows (H := H) n) :
    ∃ hu : field D basis n c ∈ (GaussianDivergence.divergence D basis).domain,
      GaussianDivergence.divergence D basis ⟨field D basis n c, hu⟩ = output D basis n c := by
  have hm := mem_graph D basis n c
  have hu := LinearPMap.mem_domain_of_mem_graph hm
  refine ⟨hu, ?_⟩
  exact (GaussianDivergence.divergence D basis).mem_graph_snd_inj
    ((GaussianDivergence.divergence D basis).mem_graph ⟨field D basis n c, hu⟩) hm rfl

end BCCK.WienerDivergenceRows
