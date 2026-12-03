module
public import BCCK.FiniteWienerClosability

/-! # Actual closed original Gaussian gradient and its divergence adjoint

The gradient is the proved graph closure of the actual finite original chaos
gradient. Its adjoint is constructed in original all-W scalar L², with a
finite-polynomial duality criterion proved using the actual graph closure.
Smooth-cylinder domain correspondence and adapted Itô identification are
separate theorems, not assumptions of this construction.
-/

@[expose] public section
open MeasureTheory Set
open scoped Topology
noncomputable section
namespace BCCK.GaussianDivergence
open FiniteWienerPolynomials
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

local instance noiseSigma_fact : Fact (GivenNoiseSigma.sourceSigma D ≤ ‹MeasurableSpace Ω›) :=
  ⟨GivenNoiseSigma.sourceSigma_le D⟩

/-- The actual closed extension of the finite original Gaussian derivative. -/
def closedGradient : NoiseL2 D →ₗ.[ℝ] Lp (TemporalNoise.Space H) 2 P :=
  (derivative D basis).closure

/-- The actual closed gradient is densely defined in original all-W L². -/
theorem dense_domain : Dense ((closedGradient D basis).domain : Set (NoiseL2 D)) :=
  FiniteWienerClosability.dense_domain_closure D basis

/-- Closedness is proved by the actual finite gradient's closability. -/
theorem isClosed : (closedGradient D basis).IsClosed :=
  FiniteWienerClosability.closure_isClosed D basis

/-- Genuine divergence, as the adjoint of the actual densely defined closed gradient. -/
def divergence : Lp (TemporalNoise.Space H) 2 P →ₗ.[ℝ] NoiseL2 D :=
  (closedGradient D basis).adjoint

/-- The actual divergence is closed, with no supplied closedness premise. -/
theorem divergence_isClosed : (divergence D basis).IsClosed :=
  LinearPMap.adjoint_isClosed (dense_domain D basis)

/-- Original Hilbert-space integration by parts for the actual gradient and actual adjoint. -/
theorem duality (u : (divergence D basis).domain) (F : (closedGradient D basis).domain) :
    inner ℝ (divergence D basis u) (F : NoiseL2 D) =
      inner ℝ (u : Lp (TemporalNoise.Space H) 2 P) (closedGradient D basis F) :=
  LinearPMap.adjoint_isFormalAdjoint (dense_domain D basis) u F

/-- Every actual original finite polynomial belongs to the proved closed-gradient domain. -/
theorem integral_mem_domain (a : Coefficients H) :
    integral D basis a ∈ (closedGradient D basis).domain :=
  (derivative D basis).le_closure.1 ⟨a, rfl⟩

/-- Closure retains the actual finite gradient, with its original coefficients and degrees. -/
theorem closedGradient_integral (a : Coefficients H) :
    closedGradient D basis ⟨integral D basis a, integral_mem_domain D basis a⟩ =
      gradient D basis a := by
  have h := (derivative D basis).le_closure.2
    (x := ⟨integral D basis a, ⟨a, rfl⟩⟩)
    (y := ⟨integral D basis a, integral_mem_domain D basis a⟩) rfl
  exact h.symm.trans (derivative_integral D basis a)

/-- The true divergence satisfies the original finite-polynomial integration-by-parts tests. -/
theorem finite_duality (u : (divergence D basis).domain) (a : Coefficients H) :
    inner ℝ (divergence D basis u) (integral D basis a) =
      inner ℝ (u : Lp (TemporalNoise.Space H) 2 P) (gradient D basis a) := by
  have h := duality D basis u ⟨integral D basis a, integral_mem_domain D basis a⟩
  simpa only [closedGradient_integral] using h

/-- Exact finite-polynomial pairings extend to the actual closed graph, without a core premise. -/
theorem closed_duality_of_finite (u : Lp (TemporalNoise.Space H) 2 P) (Z : NoiseL2 D)
    (h : ∀ a : Coefficients H,
      inner ℝ Z (integral D basis a) = inner ℝ u (gradient D basis a))
    (F : (closedGradient D basis).domain) :
    inner ℝ Z (F : NoiseL2 D) = inner ℝ u (closedGradient D basis F) := by
  have hc : IsClosed {q : NoiseL2 D × Lp (TemporalNoise.Space H) 2 P |
      inner ℝ Z q.1 = inner ℝ u q.2} :=
    isClosed_eq (continuous_const.inner continuous_fst) (continuous_const.inner continuous_snd)
  have hs : ((derivative D basis).graph : Set (NoiseL2 D × Lp (TemporalNoise.Space H) 2 P)) ⊆
      {q | inner ℝ Z q.1 = inner ℝ u q.2} := by
    intro q hq
    obtain ⟨a, ha, hda⟩ := (FiniteWienerClosability.mem_graph_iff D basis q).mp hq
    change inner ℝ Z q.1 = inner ℝ u q.2
    rw [← ha, ← hda]
    exact h a
  have hx : ((F : NoiseL2 D), closedGradient D basis F) ∈
      (derivative D basis).graph.topologicalClosure := by
    rw [(FiniteWienerClosability.isClosable D basis).graph_closure_eq_closure_graph]
    exact (LinearPMap.mem_graph_iff _).mpr ⟨F, rfl, rfl⟩
  exact closure_minimal hs hc hx

/-- Finite original polynomial duality genuinely constructs divergence domain membership and value. -/
theorem divergence_of_finite (u : Lp (TemporalNoise.Space H) 2 P) (Z : NoiseL2 D)
    (h : ∀ a : Coefficients H,
      inner ℝ Z (integral D basis a) = inner ℝ u (gradient D basis a)) :
    ∃ hu : u ∈ (divergence D basis).domain, divergence D basis ⟨u, hu⟩ = Z := by
  have hall := closed_duality_of_finite D basis u Z h
  have hu := LinearPMap.mem_adjoint_domain_of_exists (T := closedGradient D basis) u ⟨Z, hall⟩
  exact ⟨hu, LinearPMap.adjoint_apply_eq (dense_domain D basis) ⟨u, hu⟩ hall⟩

/-- Exact finite original tests characterize the actual divergence graph in BOTH directions. -/
theorem divergence_graph_iff (u : Lp (TemporalNoise.Space H) 2 P) (Z : NoiseL2 D) :
    (∃ hu : u ∈ (divergence D basis).domain, divergence D basis ⟨u, hu⟩ = Z) ↔
      ∀ a : Coefficients H,
        inner ℝ Z (integral D basis a) = inner ℝ u (gradient D basis a) := by
  constructor
  · rintro ⟨hu, rfl⟩
    exact finite_duality D basis ⟨u, hu⟩
  · exact divergence_of_finite D basis u Z

end BCCK.GaussianDivergence
