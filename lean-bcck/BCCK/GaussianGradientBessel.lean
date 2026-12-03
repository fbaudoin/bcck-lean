module
public import BCCK.GaussianChaosCoefficients
public import BCCK.FiniteWienerGradientEnergy

/-! # Actual closed-gradient coefficients and genuine weighted Bessel energy

The actual finite graph pairing extends by continuity to its genuine graph
closure. Original orthogonal gradient grades then bound EVERY finite weighted
coefficient sum and prove actual summability on the closed derivative domain.
-/

@[expose] public section
open MeasureTheory Set
open scoped Topology
noncomputable section
namespace BCCK.GaussianGradientBessel
open FiniteWienerPolynomials
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "V" => Lp (TemporalNoise.Space H) 2 P
local notation "c" => GaussianChaosCoefficients.coefficient D basis
local notation "A" => gradeGradient D basis

/-- Actual finite coefficient pairings persist through the genuine closed graph. -/
theorem inner_graph_grade (F : NoiseL2 D) (G : V)
    (h : (F, G) ∈ (derivative D basis).graph.topologicalClosure)
    (n : ℕ) (g : HilbertWienerTransport.Kernel H n) :
    inner ℝ G (A n g) = inner ℝ (A n (c n F)) (A n g) := by
  have hc : IsClosed {q : NoiseL2 D × V |
      inner ℝ q.2 (A n g) = inner ℝ (A n (c n q.1)) (A n g)} :=
    isClosed_eq (continuous_snd.inner continuous_const)
      (((A n).continuous.comp ((c n).continuous.comp continuous_fst)).inner continuous_const)
  have hs : ((derivative D basis).graph : Set (NoiseL2 D × V)) ⊆
      {q | inner ℝ q.2 (A n g) = inner ℝ (A n (c n q.1)) (A n g)} := by
    intro q hq
    obtain ⟨a, ha, hda⟩ := (FiniteWienerClosability.mem_graph_iff D basis q).mp hq
    change inner ℝ q.2 (A n g) = inner ℝ (A n (c n q.1)) (A n g)
    rw [← ha, ← hda, GaussianChaosCoefficients.coefficient_integral,
      FiniteWienerClosability.inner_gradient_grade]
  exact closure_minimal hs hc h

/-- Exact finite-sum energy for arbitrary actual original symmetric kernels. -/
theorem norm_sum_grade_sq (f : (n : ℕ) → HilbertWienerTransport.Kernel H n) (s : Finset ℕ) :
    ‖∑ n ∈ s, A n (f n)‖ ^ 2 = ∑ n ∈ s, (n : ℝ) * (n.factorial : ℝ) * ‖f n‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  apply Finset.sum_congr rfl
  intro n hn
  rw [inner_sum]
  calc
    _ = inner ℝ (A n (f n)) (A n (f n)) := by
      apply Finset.sum_eq_single n
      · intro m _ hmn
        exact FiniteWienerClosability.inner_grade_of_ne D basis n m (Ne.symm hmn) (f n) (f m)
      · intro hnot
        exact False.elim (hnot hn)
    _ = _ := by rw [real_inner_self_eq_norm_sq, FiniteWienerGradientEnergy.norm_grade_sq]

/-- Each finite actual weighted chaos energy is bounded by the true graph value energy. -/
theorem sum_energy_le (F : NoiseL2 D) (G : V)
    (h : (F, G) ∈ (derivative D basis).graph.topologicalClosure) (s : Finset ℕ) :
    ∑ n ∈ s, (n : ℝ) * (n.factorial : ℝ) * ‖c n F‖ ^ 2 ≤ ‖G‖ ^ 2 := by
  let S : V := ∑ n ∈ s, A n (c n F)
  have hi : inner ℝ G S = ∑ n ∈ s, (n : ℝ) * (n.factorial : ℝ) * ‖c n F‖ ^ 2 := by
    dsimp only [S]
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [inner_graph_grade D basis F G h, real_inner_self_eq_norm_sq,
      FiniteWienerGradientEnergy.norm_grade_sq]
  have hn := norm_sum_grade_sq D basis (fun n ↦ c n F) s
  change ‖S‖ ^ 2 = _ at hn
  have he := norm_sub_sq_real G S
  nlinarith [sq_nonneg ‖G - S‖]

/-- The actual weighted source chaos energy is genuinely summable on every closed graph pair. -/
theorem summable_energy (F : NoiseL2 D) (G : V)
    (h : (F, G) ∈ (derivative D basis).graph.topologicalClosure) :
    Summable (fun n : ℕ ↦ (n : ℝ) * (n.factorial : ℝ) * ‖c n F‖ ^ 2) :=
  summable_of_sum_le (fun _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)) (sq_nonneg _)) (sum_energy_le D basis F G h)

/-- Genuine original closed-domain membership implies the literal weighted-chaos criterion. -/
theorem summable_of_mem_domain (F : (derivative D basis).closure.domain) :
    Summable (fun n : ℕ ↦ (n : ℝ) * (n.factorial : ℝ) * ‖c n F‖ ^ 2) := by
  apply summable_energy D basis F ((derivative D basis).closure F)
  rw [(FiniteWienerClosability.isClosable D basis).graph_closure_eq_closure_graph]
  exact (derivative D basis).closure.mem_graph F

end BCCK.GaussianGradientBessel
