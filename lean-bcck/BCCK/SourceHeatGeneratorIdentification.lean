module

public import BCCK.SourceHeatKernelProperties
public import BCCK.HeatGeneratorMaximality

/-! # Identification with the original semigroup and full generator

Literal kernel representatives identify the constructed heat operators with
the given source operators. Their full right-derivative graphs then identify
the original unbounded generator itself.
-/

@[expose] public section
open MeasureTheory Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.SourceHeatGeneratorIdentification

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)

local notation "P" => HeatL2Decay.evolution μ p hp hn hmass hsym r C hu

/-- The actual constructed heat family is exactly the original semigroup extension. -/
theorem evolution_eq_extend (t : ℝ) : P t = SourceSemigroupKernelSymmetry.extend s.operator t := by
  by_cases ht : 0 < t
  · rw [HeatL2Decay.evolution_of_pos μ p hp hn hmass hsym r C hu ht]
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    have horig := s.kernel t.toNNReal (Real.toNNReal_pos.mpr ht) f
    have horig' : (s.operator t.toNNReal f : X → ℝ) =ᵐ[μ]
        (fun x ↦ ∫ y, p t x y * f y ∂μ) := by
      simpa only [Real.coe_toNNReal t ht.le] using horig
    exact (HeatL2Operator.atTime_ae μ p hp hn hmass hsym r C hu t ht f).trans horig'.symm
  · have ht' : t ≤ 0 := le_of_not_gt ht
    simp only [HeatL2Decay.evolution, ht, dite_false, SourceSemigroupKernelSymmetry.extend,
      Real.toNNReal_of_nonpos ht', s.zero]

include s
/-- Original nonnegative-time continuity gives the actual constructed C0 contract. -/
theorem orbitContinuous : HeatLaplaceResolvent.OrbitContinuous μ p hp hn hmass hsym r C hu := by
  intro f
  have he : (fun t : ℝ≥0 ↦ P (t : ℝ) f) = (fun t : ℝ≥0 ↦ s.operator t f) := by
    funext t
    rw [evolution_eq_extend μ p hp hn hmass hsym r C hu s,
      SourceSemigroupKernelSymmetry.extend_coe]
  rw [he]
  exact s.continuous f

variable (hCK : ∀ a > 0, ∀ b > 0, ∀ x y,
  Integrable (fun z ↦ p a x z * p b z y) μ ∧
    (∫ z, p a x z * p b z y ∂μ) = p (a + b) x y)

/-- No restriction or extension of the source generator: the entire graphs agree. -/
theorem generator_graph_eq :
    (HeatGeneratorMaximality.operator μ p hp hn hmass hsym r C hu hCK
      (orbitContinuous μ p hp hn hmass hsym r C hu s)).graph = s.generator.graph := by
  ext q
  rw [HeatGeneratorMaximality.mem_graph_iff]
  change HasDerivWithinAt (fun t : ℝ ↦ P t q.1) q.2 (Ici 0) 0 ↔ _
  have he : (fun t : ℝ ↦ P t q.1) =
      (fun t : ℝ ↦ SourceSemigroupKernelSymmetry.extend s.operator t q.1) := by
    funext t
    rw [evolution_eq_extend μ p hp hn hmass hsym r C hu s]
  rw [he]
  exact s.graph q.1 q.2

/-- The full heat right-generator equals the given source unbounded generator. -/
theorem generator_eq :
    HeatGeneratorMaximality.operator μ p hp hn hmass hsym r C hu hCK
      (orbitContinuous μ p hp hn hmass hsym r C hu s) = s.generator :=
  LinearPMap.eq_of_eq_graph (generator_graph_eq μ p hp hn hmass hsym r C hu s hCK)

include hCK
/-- The actual heat resolvent solves the literal original generator equation on its full domain. -/
theorem resolvent_generator (u : s.generator.domain) :
    HeatLaplaceResolvent.operator μ p hp hn hmass hsym r C hu
      (orbitContinuous μ p hp hn hmass hsym r C hu s) (s.generator u) =
    HeatLaplaceResolvent.operator μ p hp hn hmass hsym r C hu
      (orbitContinuous μ p hp hn hmass hsym r C hu s) (u : Lp ℝ 2 μ) - u := by
  apply HeatGeneratorMaximality.resolvent_derivative μ p hp hn hmass hsym r C hu hCK
    (orbitContinuous μ p hp hn hmass hsym r C hu s)
  change HasDerivWithinAt (fun t : ℝ ↦ P t (u : Lp ℝ 2 μ))
    (s.generator u) (Ici 0) 0
  have he : (fun t : ℝ ↦ P t (u : Lp ℝ 2 μ)) =
      (fun t : ℝ ↦ SourceSemigroupKernelSymmetry.extend s.operator t u) := by
    funext t
    rw [evolution_eq_extend μ p hp hn hmass hsym r C hu s]
  rw [he]
  exact (s.graph u (s.generator u)).mpr (s.generator.mem_graph u)

/-- Exact original generator graph characterized by the actual inverse-resolvent equation. -/
theorem source_graph_iff_resolvent (f a : Lp ℝ 2 μ) :
    (f, a) ∈ s.generator.graph ↔
      HeatLaplaceResolvent.operator μ p hp hn hmass hsym r C hu
        (orbitContinuous μ p hp hn hmass hsym r C hu s) (f - a) = f := by
  rw [← generator_graph_eq μ p hp hn hmass hsym r C hu s hCK,
    HeatGeneratorMaximality.mem_graph_iff]
  constructor
  · exact HeatGeneratorMaximality.resolvent_sub_derivative μ p hp hn hmass hsym r C hu hCK
      (orbitContinuous μ p hp hn hmass hsym r C hu s)
  · intro h
    have hd := HeatResolventEvolution.hasDerivWithinAt_zero μ p hp hn hmass hsym r C hu hCK
      (orbitContinuous μ p hp hn hmass hsym r C hu s) (f - a)
    rw [h] at hd
    have he : f - (f - a) = a := sub_sub_cancel f a
    rw [he] at hd
    exact hd

omit [SFinite μ] in
/-- Zero extension changes no original semigroup, generator or positive-time kernel action. -/
def zeroExtendData : SourceHeatKernelProperties.SemigroupData μ (PositiveTimeHeat.zeroExtend p) where
  operator := s.operator
  comp := s.comp
  zero := s.zero
  continuous := s.continuous
  generator := s.generator
  selfadjoint := s.selfadjoint
  graph := s.graph
  kernel := by
    intro t ht f
    have he : PositiveTimeHeat.zeroExtend p (t : ℝ) = p t := by
      funext x y
      exact PositiveTimeHeat.zeroExtend_of_pos p ht x y
    rw [he]
    exact s.kernel t ht f

end BCCK.SourceHeatGeneratorIdentification
