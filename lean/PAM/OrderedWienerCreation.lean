module

public import PAM.OrderedWienerDomainHilbert
public import PAM.PredictableTensorRow

/-!
# Actual Itô creation on the deterministic ordered-simplex completion

The last chronological slot is realized as an original predictable integrand.
Agreement on actual increment words and continuity prove the Itô recursion on
the entire deterministic completion, without postulating a creation identity.
-/

@[expose] public section

open MeasureTheory UniformSpace
open scoped NNReal Topology

noncomputable section

namespace PAM.OrderedWienerCreation

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The original predictable last-interval integrand of a chronological rectangle. -/
def step (n : ℕ) (r : OrderedWienerCompletion.Rectangle V) :
    ElementaryPredictableLp.Target G N :=
  ElementaryPredictableLp.rawMap G N (Finsupp.single
    (OrderedWienerRectangles.atom N r.left r.right r.site r.ordered r.separated n) 1)

/-- The step integrates to the actual original rectangle word, with all physical
masses and covariance-null directions unchanged. -/
theorem integral_step (n : ℕ) (r : OrderedWienerCompletion.Rectangle V) :
    FullPredictableIntegral.integral G N (step G N n r) =
      OrderedWienerCompletion.rectangleIntegral N (n + 1) r := by
  apply Lp.ext
  exact (OrderedWienerRectangles.integral_atom_ae_eq N G r.left r.right r.site
    r.ordered r.separated n).trans
      (OrderedWienerLinear.wordLp_ae_eq N r.left r.right r.ordered r.separated
        (n + 1) r.site).symm

/-- Finite predictable last-slot realization, allowing arbitrary original grids. -/
def raw (n : ℕ) : (OrderedWienerCompletion.Rectangle V →₀ ℝ) →ₗ[ℝ]
    ElementaryPredictableLp.Target G N :=
  Finsupp.linearCombination ℝ (step G N n)

/-- The finite creation/Itô identity is derived from actual increment products. -/
theorem integral_raw (n : ℕ) (c : OrderedWienerCompletion.Rectangle V →₀ ℝ) :
    FullPredictableIntegral.integral G N (raw G N n c) =
      OrderedWienerCompletion.rawIntegral N (n + 1) c := by
  classical
  simp only [raw, OrderedWienerCompletion.rawIntegral, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum, map_smul, integral_step]

/-- Its norm agrees with the independently constructed deterministic tensor norm.
Only the previously constructed first Itô isometry is used in this derivation. -/
theorem norm_raw (n : ℕ) (c : OrderedWienerCompletion.Rectangle V →₀ ℝ) :
    ‖raw G N n c‖ = ‖OrderedWienerCompletion.rawTensor G N (n + 1) c‖ := by
  rw [← (FullPredictableIntegral.integral G N).norm_map (raw G N n c), integral_raw,
    OrderedWienerCompletion.norm_rawIntegral]

/-- Last-slot predictable realization through the original deterministic
covariance-null quotient and Hilbert-norm completion. -/
def lift (n : ℕ) : OrderedWienerCompletion.Domain G N (n + 1) →ₗᵢ[ℝ]
    ElementaryPredictableLp.Target G N :=
  IsometricCompletionTransport.completed (OrderedWienerCompletion.rawTensor G N (n + 1))
    (raw G N n) (norm_raw G N n)

/-- Finite agreement of the completed last-slot realization. -/
theorem lift_mk (n : ℕ) (c : OrderedWienerCompletion.Rectangle V →₀ ℝ) :
    lift G N n
      ((SeparationQuotient.mk c : OrderedWienerCompletion.NullQuotient G N (n + 1)) :
        OrderedWienerCompletion.Domain G N (n + 1)) = raw G N n c :=
  IsometricCompletionTransport.completed_mk _ _ _ c

/-- Every constructed ordered multiple integral is the actual Itô integral of
its last-slot predictable realization, on the whole deterministic completion. -/
theorem integral_lift (n : ℕ) (h : OrderedWienerCompletion.Domain G N (n + 1)) :
    FullPredictableIntegral.integral G N (lift G N n h) =
      OrderedWienerCompletion.integral G N (n + 1) h := by
  refine Completion.induction_on h
    (isClosed_eq ((FullPredictableIntegral.integral G N).continuous.comp
      (lift G N n).continuous) (OrderedWienerCompletion.integral G N (n + 1)).continuous) ?_
  intro q
  obtain ⟨c, rfl⟩ := SeparationQuotient.surjective_mk q
  erw [lift_mk G N n c, OrderedWienerCompletion.integral_mk G N (n + 1) c]
  exact integral_raw G N n c

/-- The completed last-slot realization has precisely the closed image of
literal predictable rectangle integrands. -/
theorem range_lift (n : ℕ) :
    Set.range (lift G N n) = closure (Set.range (raw G N n)) :=
  IsometricCompletionTransport.range_completed _ _ _

/-- The elementary spatial atom is precisely the original coordinate vector. -/
theorem atomVector_eq_vector (A : IntrinsicSimpleIntegral.Atom N) :
    ElementarySpatialField.atomVector G N A = CoordinateNoiseIntegral.vector G N A.site := by
  rw [CoordinateNoiseIntegral.vector, SpatialCovarianceHilbert.embed_single_smul]
  rfl

/-- The last-slot lift retains the literal original physical predictable row. -/
theorem step_ae_eq (n : ℕ) (r : OrderedWienerCompletion.Rectangle V) :
    (step G N n r).val =ᵐ[HilbertStepEnergy.timeMeasure.prod μ]
      (fun p ↦ (Set.Ioc (r.left n) (r.right n)).indicator
        (fun _ ↦ OrderedWienerRectangles.word N r.left r.right r.site n p.2 •
          CoordinateNoiseIntegral.vector G N (r.site n)) p.1) := by
  apply (ElementaryPredictableLp.rawLp_ae_eq G N _).trans
  apply Filter.Eventually.of_forall
  intro p
  simp only [ElementarySpatialField.fieldMap, Finsupp.linearCombination_single,
    one_smul, ElementarySpatialField.atomField, atomVector_eq_vector,
    OrderedWienerRectangles.atom, PredictableStep.step]
  by_cases h : p.1 ∈ Set.Ioc (r.left n) (r.right n) <;> simp [h]

end PAM.OrderedWienerCreation
