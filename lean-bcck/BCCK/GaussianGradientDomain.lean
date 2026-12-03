module
public import BCCK.GaussianGradientBessel
public import PAM.OrthogonalHilbertSummability

/-! # Exact weighted-chaos domain of the actual closed original gradient

Actual orthogonal series and actual finite Gaussian polynomial approximants
prove both directions for the genuine graph closure. This is not an assumed
Fock unitary or a conventional smooth-cylinder core identification.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped DirectSum Topology Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.GaussianGradientDomain
open FiniteWienerPolynomials
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "V" => Lp (TemporalNoise.Space H) 2 P
local notation "c" => GaussianChaosCoefficients.coefficient D basis
local notation "A" => gradeGradient D basis

/-- Actual finite original coefficient truncation, for every finite set of original degrees. -/
def truncation (f : (n : ℕ) → HilbertWienerTransport.Kernel H n) (s : Finset ℕ) : Coefficients H :=
  ∑ n ∈ s, DirectSum.lof ℝ ℕ (fun j ↦ ↥(HilbertWienerTransport.Kernel H j)) n (f n)

/-- Genuine scalar integrals of finite truncations are their literal original chaos sums. -/
theorem integral_partial (f : (n : ℕ) → HilbertWienerTransport.Kernel H n) (s : Finset ℕ) :
    integral D basis (truncation f s) = ∑ n ∈ s, gradeIntegral D basis n (f n) := by
  simp only [truncation, map_sum, integral_lof]

/-- Actual finite gradients of truncations retain their literal vector-valued grade sums. -/
theorem gradient_partial (f : (n : ℕ) → HilbertWienerTransport.Kernel H n) (s : Finset ℕ) :
    gradient D basis (truncation f s) = ∑ n ∈ s, A n (f n) := by
  simp only [truncation, map_sum, gradient, DirectSum.toModule_lof]
  rfl

/-- Literal weighted summability proves genuine vector-valued original gradient summability. -/
theorem summable_gradient (f : (n : ℕ) → HilbertWienerTransport.Kernel H n)
    (hw : Summable (fun n : ℕ ↦ (n : ℝ) * (n.factorial : ℝ) * ‖f n‖ ^ 2)) :
    Summable (fun n ↦ A n (f n)) := by
  apply PAM.OrthogonalHilbertSeries.summable
  · intro m n hmn
    exact FiniteWienerClosability.inner_grade_of_ne D basis m n hmn (f m) (f n)
  · simpa only [FiniteWienerGradientEnergy.norm_grade_sq] using hw

/-- The original canonical expansion converges in actual NoiseL2, not only ambient scalar L². -/
theorem hasSum_noise (F : NoiseL2 D) :
    HasSum (fun n ↦ gradeIntegral D basis n (c n F)) F := by
  exact (Topology.IsInducing.hasSum_iff (g := (NoiseL2 D).subtypeL.toAddMonoidHom)
    (show Topology.IsInducing ((NoiseL2 D).subtypeL.toAddMonoidHom : NoiseL2 D → Lp ℝ 2 P)
      from Topology.IsEmbedding.subtypeVal.isInducing)
    (fun n ↦ gradeIntegral D basis n (c n F)) F).mp
      (GaussianChaosCoefficients.hasSum_coefficients D basis F)

/-- Actual finite pairs converge to the genuine graph pair specified by weighted energy. -/
theorem mem_graph_of_summable (F : NoiseL2 D)
    (hw : Summable (fun n : ℕ ↦ (n : ℝ) * (n.factorial : ℝ) * ‖c n F‖ ^ 2)) :
    (F, ∑' n, A n (c n F)) ∈ (derivative D basis).closure.graph := by
  have hs := summable_gradient D basis (fun n ↦ c n F) hw
  have hscalar : Tendsto (fun s : Finset ℕ ↦ integral D basis (truncation (fun n ↦ c n F) s))
      atTop (𝓝 F) := by
    simpa only [integral_partial, HasSum, SummationFilter.unconditional_filter] using
      hasSum_noise D basis F
  have hvector : Tendsto (fun s : Finset ℕ ↦ gradient D basis (truncation (fun n ↦ c n F) s))
      atTop (𝓝 (∑' n, A n (c n F))) := by
    simpa only [gradient_partial, HasSum, SummationFilter.unconditional_filter] using hs.hasSum
  have hp := hscalar.prodMk_nhds hvector
  have hclosed := (derivative D basis).graph.isClosed_topologicalClosure
  have he : ∀ᶠ s : Finset ℕ in atTop,
      (integral D basis (truncation (fun n ↦ c n F) s),
        gradient D basis (truncation (fun n ↦ c n F) s)) ∈
        (derivative D basis).graph.topologicalClosure :=
    Eventually.of_forall (fun s ↦ (derivative D basis).graph.le_topologicalClosure
      ((FiniteWienerClosability.mem_graph_iff D basis _).mpr ⟨_, rfl, rfl⟩))
  have hm := hclosed.mem_of_tendsto hp he
  rwa [(FiniteWienerClosability.isClosable D basis).graph_closure_eq_closure_graph] at hm

/-- EXACT domain equivalence for the genuine original closed finite-Gaussian derivative. -/
theorem mem_domain_iff (F : NoiseL2 D) :
    F ∈ (derivative D basis).closure.domain ↔
      Summable (fun n : ℕ ↦ (n : ℝ) * (n.factorial : ℝ) * ‖c n F‖ ^ 2) := by
  constructor
  · intro hF
    exact GaussianGradientBessel.summable_of_mem_domain D basis ⟨F, hF⟩
  · intro hw
    exact LinearPMap.mem_domain_of_mem_graph (mem_graph_of_summable D basis F hw)

/-- The actual closed gradient is the unconditional sum of its original graded components. -/
theorem closure_eq_tsum (F : (derivative D basis).closure.domain) :
    (derivative D basis).closure F = ∑' n, A n (c n F) := by
  have hw := (mem_domain_iff D basis F).mp F.property
  exact (derivative D basis).closure.mem_graph_snd_inj
    ((derivative D basis).closure.mem_graph F) (mem_graph_of_summable D basis F hw) rfl

/-- The original closed derivative has the exact actual weighted factorial HasSum energy. -/
theorem hasSum_energy (F : (derivative D basis).closure.domain) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * (n.factorial : ℝ) * ‖c n F‖ ^ 2)
      (‖(derivative D basis).closure F‖ ^ 2) := by
  have hw := (mem_domain_iff D basis F).mp F.property
  have hs := (summable_gradient D basis (fun n ↦ c n F) hw).hasSum
  have hn : Tendsto (fun s : Finset ℕ ↦ ‖∑ n ∈ s, A n (c n F)‖ ^ 2) atTop
      (𝓝 (‖∑' n, A n (c n F)‖ ^ 2)) := hs.norm.pow 2
  rw [closure_eq_tsum]
  simpa only [HasSum, SummationFilter.unconditional_filter,
    GaussianGradientBessel.norm_sum_grade_sq] using hn

/-- Exact original chaos formula for the energy of the genuine closed operator. -/
theorem norm_closure_sq (F : (derivative D basis).closure.domain) :
    ‖(derivative D basis).closure F‖ ^ 2 =
      ∑' n : ℕ, (n : ℝ) * (n.factorial : ℝ) * ‖c n F‖ ^ 2 :=
  (hasSum_energy D basis F).tsum_eq.symm

/-- The same exact domain criterion holds for ANY genuine original Wiener expansion. -/
theorem mem_domain_iff_of_hasSum (F : NoiseL2 D)
    (f : (n : ℕ) → HilbertWienerTransport.Kernel H n)
    (hf : HasSum (fun n ↦ HilbertWienerTransport.integral D basis n (f n)) F.val) :
    F ∈ (derivative D basis).closure.domain ↔
      Summable (fun n : ℕ ↦ (n : ℝ) * (n.factorial : ℝ) * ‖f n‖ ^ 2) := by
  rw [mem_domain_iff]
  simp only [GaussianChaosCoefficients.coefficient_of_hasSum D basis F f hf]

/-- Actual original kernels of any represented closed-domain F retain exact derivative energy. -/
theorem hasSum_energy_of_hasSum (F : (derivative D basis).closure.domain)
    (f : (n : ℕ) → HilbertWienerTransport.Kernel H n)
    (hf : HasSum (fun n ↦ HilbertWienerTransport.integral D basis n (f n)) F.val.val) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * (n.factorial : ℝ) * ‖f n‖ ^ 2)
      (‖(derivative D basis).closure F‖ ^ 2) := by
  simpa only [GaussianChaosCoefficients.coefficient_of_hasSum D basis F.val f hf] using
    hasSum_energy D basis F

end BCCK.GaussianGradientDomain
