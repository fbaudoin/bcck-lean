module

public import PAM.OrderedWienerDensity
public import PAM.OrderedWienerPure
public import PAM.OrderedWienerIntegral

/-!
# Transfer of deterministic coordinate density through Hilbert tensor powers

Closed-subspace membership is extended one slot at a time using the proved
first-domain coordinate density. The completed symmetric rectangle image is
closed because its factorial-normalized realization is an actual isometry.
-/

@[expose] public section

open MeasureTheory UniformSpace
open scoped NNReal Topology BigOperators

noncomputable section

namespace PAM.OrderedWienerDensityTransfer

universe u

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The literal symmetric pure tensor as an actual continuous multilinear map. -/
def symMultilinear (n : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ H) (OrderedWienerTensor.HilbertPower H n) :=
  (OrderedWienerTensor.average H n).compContinuousMultilinearMap
    ((Completion.toComplₗᵢ : OrderedWienerTensor.Power H n →ₗᵢ[ℝ]
      OrderedWienerTensor.HilbertPower H n).toContinuousLinearMap.compContinuousMultilinearMap
        (OrderedWienerTensor.pureContinuousMultilinear H n))

/-- The multilinear map uses exactly the previous `1/n!` average. -/
theorem symMultilinear_apply (n : ℕ) (h : Fin n → H) :
    symMultilinear H n h = OrderedWienerTensor.sym H h :=
  OrderedWienerTensor.average_pureHilbert H h

section CoordinateDensity

variable {Ω V F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Proved first-domain coordinate density transfers through every continuous
multilinear map, with no whole-space separability or vertex countability premise. -/
theorem mem_of_cutoff_tuples {n : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ OrderedWienerFirst.Domain G N) F)
    (S : Submodule ℝ F) (hS : IsClosed (S : Set F))
    (hcut : ∀ (a b : Fin n → ℝ≥0) (y : Fin n → V),
      T (fun i ↦ OrderedWienerFirst.cutoff G N (a i) (b i) (y i)) ∈ S)
    (h : Fin n → OrderedWienerFirst.Domain G N) : T h ∈ S := by
  classical
  have hI : ∀ I : Finset (Fin n), ∀ f : Fin n → OrderedWienerFirst.Domain G N,
      (∀ i, i ∉ I → ∃ a b y, f i = OrderedWienerFirst.cutoff G N a b y) → T f ∈ S := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      intro f hf
      choose a b y hy using fun i ↦ hf i (Finset.notMem_empty _)
      have he : f = fun i ↦ OrderedWienerFirst.cutoff G N (a i) (b i) (y i) := funext hy
      rw [he]
      exact hcut a b y
    | @insert i I hi ih =>
      intro f hf
      let A : Submodule ℝ (OrderedWienerFirst.Domain G N) :=
        { carrier := {x | T (Function.update f i x) ∈ S}
          zero_mem' := by
            change T (Function.update f i 0) ∈ S
            rw [T.map_coord_zero i (Function.update_self i 0 f)]
            exact S.zero_mem
          add_mem' := by
            intro x y hx hy
            change T (Function.update f i (x + y)) ∈ S
            rw [T.map_update_add]
            exact S.add_mem hx hy
          smul_mem' := by
            intro r x hx
            change T (Function.update f i (r • x)) ∈ S
            rw [T.map_update_smul]
            exact S.smul_mem r hx }
      have hA : IsClosed (A : Set (OrderedWienerFirst.Domain G N)) :=
        hS.preimage (T.cont.comp (continuous_const.update i continuous_id))
      have hcutA (a b : ℝ≥0) (y : V) : OrderedWienerFirst.cutoff G N a b y ∈ A := by
        apply ih
        intro j hj
        by_cases hji : j = i
        · subst j
          exact ⟨a, b, y, Function.update_self i _ f⟩
        · obtain ⟨a', b', y', he⟩ := hf j (by simp only [Finset.mem_insert, not_or]; exact ⟨hji, hj⟩)
          exact ⟨a', b', y', (Function.update_of_ne hji _ _).trans he⟩
      have hmem := OrderedWienerDensity.mem_of_cutoffs G N A hA hcutA (f i)
      change T (Function.update f i (f i)) ∈ S at hmem
      simpa only [Function.update_eq_self] using hmem
  exact hI Finset.univ h (fun i hi ↦ False.elim (hi (Finset.mem_univ i)))

/-- A closed subspace containing all symmetric coordinate cutoff tuples contains
the entire standard symmetric Hilbert power. -/
theorem mem_symmetric_of_cutoff_tuples {n : ℕ}
    (S : Submodule ℝ (OrderedWienerTensor.HilbertPower (OrderedWienerFirst.Domain G N) n))
    (hS : IsClosed (S : Set (OrderedWienerTensor.HilbertPower (OrderedWienerFirst.Domain G N) n)))
    (hcut : ∀ (a b : Fin n → ℝ≥0) (y : Fin n → V),
      OrderedWienerTensor.sym (OrderedWienerFirst.Domain G N)
        (fun i ↦ OrderedWienerFirst.cutoff G N (a i) (b i) (y i)) ∈ S)
    (h : OrderedWienerTensor.SymmetricPower (OrderedWienerFirst.Domain G N) n) :
    h.val ∈ S := by
  have hp (f : Fin n → OrderedWienerFirst.Domain G N) :
      OrderedWienerTensor.sym (OrderedWienerFirst.Domain G N) f ∈ S := by
    simpa only [symMultilinear_apply] using
      mem_of_cutoff_tuples G N (symMultilinear (OrderedWienerFirst.Domain G N) n) S hS
        (fun a b y ↦ by simpa only [symMultilinear_apply] using hcut a b y) f
  have hle : (Submodule.span ℝ
      (Set.range (OrderedWienerTensor.sym (OrderedWienerFirst.Domain G N) (n := n)))).topologicalClosure ≤ S :=
    Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr (by rintro _ ⟨f, rfl⟩; exact hp f)) hS
  apply hle
  rw [← OrderedWienerTensor.symmetricSubmodule_eq_closure_span_sym]
  exact h.property

end CoordinateDensity

section CompletedRange

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

set_option maxHeartbeats 800000 in
/-- The deterministic symmetric tensor image is closed in the original Hilbert
norm; factorial normalization is a nonzero scalar and its normalized map is isometric. -/
theorem isClosed_range_tensor (n : ℕ) :
    IsClosed (Set.range (OrderedWienerIntegral.tensor G N n)) := by
  have he : Set.range (OrderedWienerIntegral.tensor G N n) =
      Set.range (OrderedWienerIntegral.normalized G N n) := by
    ext x
    constructor
    · rintro ⟨h, rfl⟩
      refine ⟨(Real.sqrt (Nat.factorial n : ℝ))⁻¹ • h, ?_⟩
      rw [map_smul]
      rfl
    · rintro ⟨h, rfl⟩
      refine ⟨Real.sqrt (Nat.factorial n : ℝ) • h, ?_⟩
      change (Real.sqrt (Nat.factorial n : ℝ))⁻¹ •
        OrderedWienerIntegral.normalized G N n (Real.sqrt (Nat.factorial n : ℝ) • h) = _
      rw [map_smul, smul_smul, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by positivity))),
        one_smul]
  rw [he]
  exact (OrderedWienerIntegral.normalized G N n).isometry.isUniformInducing.isComplete_range.isClosed

/-- Every literal chronological rectangle already belongs to the completed image. -/
theorem rectangle_mem_range_tensor (n : ℕ) (r : OrderedWienerCompletion.Rectangle V) :
    OrderedWienerIntegral.rectangle G N n r ∈
      LinearMap.range (OrderedWienerIntegral.tensor G N n).toLinearMap := by
  refine ⟨((SeparationQuotient.mk (Finsupp.single r 1) :
    OrderedWienerCompletion.NullQuotient G N n) : OrderedWienerCompletion.Domain G N n), ?_⟩
  erw [OrderedWienerIntegral.tensor_mk]
  simp only [OrderedWienerIntegral.rawSym, Finsupp.linearCombination_single, one_smul]

end CompletedRange

end PAM.OrderedWienerDensityTransfer
