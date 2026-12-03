module
public import BCCK.WickDiagonalDensity

/-! # Original Wick polynomial graph core

The span of literal normalized one-direction Wick cylinder graph pairs has
closure equal to the genuine closed chaos-gradient graph. This polynomial
core statement does not identify the whole conventional smooth-cylinder class.
-/

@[expose] public section
open MeasureTheory Set
open scoped Topology DirectSum
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.WickPolynomialCore
open FiniteWienerPolynomials
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "T" => TemporalNoise.Space H
local notation "V" => Lp T 2 P

/-- The actual bounded scalar/vector graph pair at a single symmetric degree. -/
def gradePair (n : ℕ) : HilbertWienerTransport.Kernel H n →L[ℝ] NoiseL2 D × V :=
  (gradeIntegral D basis n).prod (gradeGradient D basis n)

/-- Finite linear combinations of actual original normalized Wick cylinder graph pairs. -/
def polynomialGraph : Submodule ℝ (NoiseL2 D × V) := Submodule.span ℝ
  (Set.range (fun q : ℕ × T ↦ gradePair D basis q.1 (WickCylinderGradient.kernel q.1 q.2)))

/-- Each actual Wick generator is a finite original Gaussian derivative graph pair. -/
theorem polynomialGraph_le_finite : polynomialGraph D basis ≤ (derivative D basis).graph := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨n, h⟩, rfl⟩
  apply (FiniteWienerClosability.mem_graph_iff D basis _).mpr
  refine ⟨DirectSum.lof ℝ ℕ (fun j ↦ ↥(HilbertWienerTransport.Kernel H j)) n
    (WickCylinderGradient.kernel n h), ?_, ?_⟩
  · exact integral_lof D basis n _
  · change gradient D basis _ = gradeGradient D basis n _
    exact DirectSum.toModule_lof (φ := fun j ↦ (gradeGradient D basis j).toLinearMap) ℝ n _

/-- Original diagonal density and continuity put EVERY completed symmetric graph
pair in the closure of the literal polynomial graph. -/
theorem gradePair_mem_closure (n : ℕ) (f : HilbertWienerTransport.Kernel H n) :
    gradePair D basis n f ∈ (polynomialGraph D basis).topologicalClosure := by
  classical
  let Q := (polynomialGraph D basis).topologicalClosure.comap (gradePair D basis n).toLinearMap
  have hQ : IsClosed (Q : Set (HilbertWienerTransport.Kernel H n)) :=
    (polynomialGraph D basis).isClosed_topologicalClosure.preimage (gradePair D basis n).continuous
  have hs : Submodule.span ℝ (Set.range (PAM.WienerDiagonalTensor.diagonal T n)) ≤ Q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨h, rfl⟩
    have hp : gradePair D basis n (WickCylinderGradient.kernel n h) ∈
        polynomialGraph D basis := Submodule.subset_span ⟨(n, h), rfl⟩
    have hc := (polynomialGraph D basis).topologicalClosure.smul_mem (n.factorial : ℝ)
      ((polynomialGraph D basis).le_topologicalClosure hp)
    change gradePair D basis n (PAM.WienerDiagonalTensor.diagonal T n h) ∈
      (polynomialGraph D basis).topologicalClosure
    have he : (n.factorial : ℝ) • WickCylinderGradient.kernel n h =
        PAM.WienerDiagonalTensor.diagonal T n h := by
      simp [WickCylinderGradient.kernel, smul_smul, Nat.factorial_ne_zero]
    rw [← he, map_smul]
    exact hc
  have ht : (⊤ : Submodule ℝ (HilbertWienerTransport.Kernel H n)) ≤ Q := by
    rw [← Submodule.dense_iff_topologicalClosure_eq_top.mp
      (WickDiagonalDensity.diagonal_span_dense D basis n)]
    exact Submodule.topologicalClosure_minimal _ hs hQ
  exact ht (Submodule.mem_top)

/-- Every original finite chaos polynomial graph pair is approximable in graph
norm by actual finite sums of ordinary one-direction Wick cylinders. -/
theorem finitePair_mem_closure (a : Coefficients H) :
    (integral D basis a, gradient D basis a) ∈ (polynomialGraph D basis).topologicalClosure := by
  classical
  induction a using DirectSum.induction_on with
  | zero =>
    simpa only [map_zero, Prod.zero_eq_mk] using
      (polynomialGraph D basis).topologicalClosure.zero_mem
  | of n f =>
    change (integral D basis (DirectSum.lof ℝ ℕ _ n f),
      gradient D basis (DirectSum.lof ℝ ℕ _ n f)) ∈ _
    rw [integral_lof, gradient, DirectSum.toModule_lof]
    change (gradeIntegral D basis n f, gradeGradient D basis n f) ∈ _
    exact gradePair_mem_closure D basis n f
  | add a b ha hb =>
    simpa only [map_add, Prod.mk_add_mk] using
      (polynomialGraph D basis).topologicalClosure.add_mem ha hb

/-- Exact graph-core identity for literal original Wick polynomial cylinders.
The closure is proved; it is not an assumed smooth-cylinder core hypothesis. -/
theorem closure_polynomialGraph : (polynomialGraph D basis).topologicalClosure =
    (GaussianDivergence.closedGradient D basis).graph := by
  rw [GaussianDivergence.closedGradient,
    ← (FiniteWienerClosability.isClosable D basis).graph_closure_eq_closure_graph]
  apply le_antisymm
  · exact Submodule.topologicalClosure_mono (polynomialGraph_le_finite D basis)
  · apply Submodule.topologicalClosure_minimal
    · intro q hq
      obtain ⟨a, ha, hg⟩ := (FiniteWienerClosability.mem_graph_iff D basis q).mp hq
      rcases q with ⟨x, y⟩
      change integral D basis a = x at ha
      change gradient D basis a = y at hg
      rw [← ha, ← hg]
      exact finitePair_mem_closure D basis a
    · exact (polynomialGraph D basis).isClosed_topologicalClosure

end BCCK.WickPolynomialCore
