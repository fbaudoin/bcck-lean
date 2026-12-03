module
public import BCCK.HeatKernelTimeDerivative
public import BCCK.SourceHeatGeneratorIdentification

/-! # The original unbounded generator acts on every positive-time heat row -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace NNReal ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.SourceHeatHalfTimeDerivative

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)

local notation "H" => Lp ℝ 2 μ
local notation "P" => SourceSemigroupKernelSymmetry.extend s.operator
local notation "row" => HeatRows.row μ p k.measurable k.symmetric k.chapman
local notation "hc" =>
  SourceHeatGeneratorIdentification.orbitContinuous μ p k.measurable k.nonneg k.mass k.symmetric r C hu s
local notation "D" =>
  HeatOperatorDerivative.derivative μ p k.measurable k.nonneg k.mass k.symmetric r C hu hc k.chapman
local notation "liftReal" => HeatResolventComplexification.ofReal μ
local notation "takeReal" => HeatResolventComplexification.realPart μ

/-- The positive-time derivative acts on the actual original real heat evolution. -/
theorem hasDerivAt_evolution (t : ℝ) (ht : 0 < t) (f : H) :
    HasDerivAt (fun a ↦ P a f) (takeReal (D t (liftReal f))) t := by
  have h := HeatOperatorDerivative.hasDerivAt_real_evolution_apply μ p k.measurable
    k.nonneg k.mass k.symmetric r C hu hc k.chapman t ht f
  simpa only [SourceHeatGeneratorIdentification.evolution_eq_extend μ p k.measurable
    k.nonneg k.mass k.symmetric r C hu s] using h

/-- Positive-time original heat evolution lies in the graph of the given generator,
and its generator value is the positive-time derivative. -/
theorem evolution_mem_graph (t : ℝ) (ht : 0 < t) (f : H) :
    (P t f, takeReal (D t (liftReal f))) ∈ s.generator.graph := by
  apply (s.graph _ _).mp
  have hs : HasDerivAt (fun a : ℝ ↦ a + t) 1 0 := (hasDerivAt_id 0).add_const t
  have h := (hasDerivAt_evolution μ p k r C hu s t ht f).scomp_of_eq 0 hs (zero_add t).symm
  have hshift : HasDerivAt (fun a : ℝ ↦ P (a + t) f) (takeReal (D t (liftReal f))) 0 := by
    simpa only [id_eq, zero_add, Function.comp_def, one_smul] using h
  apply hshift.hasDerivWithinAt.congr
  · intro a ha
    exact congrArg (fun L : H →L[ℝ] H ↦ L f)
      (SourceSemigroupKernelSymmetry.extend_comp s.operator s.comp a t ha ht.le)
  · exact congrArg (fun L : H →L[ℝ] H ↦ L f)
      (SourceSemigroupKernelSymmetry.extend_comp s.operator s.comp 0 t le_rfl ht.le)

include hu in
/-- The actual original heat semigroup shifts each positive-time row by CK. -/
theorem evolution_row (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x : X) :
    P a (row b hb x) = row (a + b) (add_pos ha hb) x := by
  rw [← SourceHeatGeneratorIdentification.evolution_eq_extend μ p k.measurable
    k.nonneg k.mass k.symmetric r C hu s]
  exact InverseHeatRows.evolution_row μ p k.measurable k.nonneg k.mass k.symmetric
    r C hu k.chapman a b ha hb x

/-- The actual row at a time sum lies in the given generator graph, with the
generator given by differentiating the late heat evolution of the earlier row. -/
theorem row_mem_graph_add (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x : X) :
    (row (a + b) (add_pos ha hb) x, takeReal (D a (liftReal (row b hb x)))) ∈
      s.generator.graph := by
  rw [← evolution_row μ p k r C hu s a b ha hb x]
  exact evolution_mem_graph μ p k r C hu s a ha (row b hb x)

include hu in
/-- Every positive-time literal heat row is in the domain of the given, generally
unbounded, source generator. -/
theorem row_mem_domain (t : ℝ) (ht : 0 < t) (x : X) :
    row t ht x ∈ s.generator.domain := by
  apply LinearPMap.mem_domain_of_mem_graph
  simpa only [add_halves] using
    row_mem_graph_add μ p k r C hu s (t / 2) (t / 2) (half_pos ht) (half_pos ht) x

/-- The actual original generator applied to a genuine positive-time row. -/
def generatorRow (t : ℝ) (ht : 0 < t) (x : X) : H :=
  s.generator ⟨row t ht x, row_mem_domain μ p k r C hu s t ht x⟩

/-- At a time sum, the original row generator is the derivative of the heat
evolution of the earlier row. -/
theorem generatorRow_add (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x : X) :
    generatorRow μ p k r C hu s (a + b) (add_pos ha hb) x =
      takeReal (D a (liftReal (row b hb x))) :=
  s.generator.mem_graph_snd_inj (s.generator.mem_graph
    ⟨row (a + b) (add_pos ha hb) x, row_mem_domain μ p k r C hu s (a + b) (add_pos ha hb) x⟩)
    (row_mem_graph_add μ p k r C hu s a b ha hb x) rfl

/-- The scalar derivative of the original kernel is the original generator
on the left half-time heat row paired with the right half-time heat row. -/
theorem hasDerivAt_kernel_halfTime (t : ℝ) (ht : 0 < t) (x z : X) :
    HasDerivAt (fun u ↦ p u x z)
      (inner ℝ (generatorRow μ p k r C hu s (t / 2) (half_pos ht) x)
        (row (t / 2) (half_pos ht) z)) t := by
  let a := t / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have hs : t - (a + t / 2) = a := by dsimp [a]; ring
  have h := hasDerivAt_evolution μ p k r C hu s a ha (row a ha x)
  have hshift : HasDerivAt (fun u : ℝ ↦ u - (a + t / 2)) 1 t :=
    (hasDerivAt_id t).sub_const _
  have hd := h.scomp_of_eq t hshift hs.symm
  simp only [Function.comp_def, one_smul] at hd
  have he : a + a = t / 2 := by dsimp [a]; ring
  have hgen := generatorRow_add μ p k r C hu s a a ha ha x
  rw [← hgen] at hd
  have hd' : HasDerivAt (fun u ↦ P (u - (a + t / 2)) (row a ha x))
      (generatorRow μ p k r C hu s (t / 2) (half_pos ht) x) t := by
    simpa only [he] using hd
  let A := innerSL ℝ (row (t / 2) (half_pos ht) z)
  have hpair := A.hasFDerivAt.comp_hasDerivAt t hd'
  simp only [A, innerSL_apply_apply] at hpair
  rw [real_inner_comm]
  apply hpair.congr_of_eventuallyEq
  have hcut : a + t / 2 < t := by dsimp [a]; linarith
  filter_upwards [eventually_gt_nhds hcut] with u hu'
  change p u x z = inner ℝ (row (t / 2) (half_pos ht) z) (P (u - (a + t / 2)) (row a ha x))
  rw [real_inner_comm, evolution_row μ p k r C hu s _ _ (sub_pos.mpr hu') ha,
    HeatKernelTimeDerivative.inner_rows μ p k.measurable k.symmetric k.chapman]
  congr 1
  ring

/-- The derivative identity uses the original real generator and the actual original rows. -/
theorem deriv_kernel_halfTime (t : ℝ) (ht : 0 < t) (x z : X) :
    deriv (fun u ↦ p u x z) t =
      inner ℝ (generatorRow μ p k r C hu s (t / 2) (half_pos ht) x)
        (row (t / 2) (half_pos ht) z) :=
  (hasDerivAt_kernel_halfTime μ p k r C hu s t ht x z).deriv

include k hu s in
/-- The derivative is continuous at every positive time. -/
theorem continuousAt_row_pair (t : ℝ) (ht : 0 < t) (x z : X) :
    ContinuousAt (fun u : ℝ ↦ deriv (fun v ↦ p v x z) u) t :=
  (HeatKernelTimeDerivative.continuousOn_deriv_kernel μ p k.measurable k.nonneg k.mass
    k.symmetric r C hu hc k.chapman x z).continuousAt (isOpen_Ioi.mem_nhds ht)

end BCCK.SourceHeatHalfTimeDerivative
