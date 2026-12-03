module

public import BCCK.HeatKernelTimeDerivative
public import BCCK.InverseHeatRows
public import BCCK.NestedL2Sections
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Actual original heat rows in the full unbounded generator domain

Operator-norm differentiation produces genuine L² row derivatives. Countable
forward differences and an a.e. subsequence identify them with the literal
pointwise time derivatives, without a continuous point evaluation on L².
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.HeatRowGenerator

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hc : HeatLaplaceResolvent.OrbitContinuous μ p hp hn hmass hsym r C hu)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)

local notation "row" => HeatRows.row μ p hp hsym hCK
local notation "P" => HeatL2Decay.evolution μ p hp hn hmass hsym r C hu

/-- A total L² curve with the actual heat row at every positive time. -/
def curve (x : X) (t : ℝ) : Lp ℝ 2 μ := if ht : 0 < t then row t ht x else 0

omit [SFinite μ] in
/-- The positive-time curve is exactly the original physical heat row. -/
theorem curve_pos (x : X) (t : ℝ) (ht : 0 < t) : curve μ p hp hsym hCK x t = row t ht x := by
  simp only [curve, dite_eq_left ht]

/-- The actual L² derivative, constructed by differentiating heat on a fixed half-time row. -/
def rowDerivative (t : ℝ) (ht : 0 < t) (x : X) : Lp ℝ 2 μ :=
  HeatResolventComplexification.realPart μ
    (HeatOperatorDerivative.derivative μ p hp hn hmass hsym r C hu hc hCK (t - t / 2)
      (HeatResolventComplexification.ofReal μ (row (t / 2) (half_pos ht) x)))

/-- The actual positive-time row curve has this genuine strong L² derivative. -/
theorem hasDerivAt_curve (t : ℝ) (ht : 0 < t) (x : X) :
    HasDerivAt (curve μ p hp hsym hCK x)
      (rowDerivative μ p hp hn hmass hsym r C hu hc hCK t ht x) t := by
  have hd := (HeatOperatorDerivative.hasDerivAt_real_evolution_apply μ p hp hn hmass hsym
    r C hu hc hCK (t - t / 2) (by linarith) (row (t / 2) (half_pos ht) x)).scomp t
      ((hasDerivAt_id t).sub_const (t / 2))
  simp only [one_smul] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds (show t / 2 < t by linarith)] with a ha
  rw [curve_pos μ p hp hsym hCK x a (by linarith)]
  have he := InverseHeatRows.evolution_row μ p hp hn hmass hsym r C hu hCK
    (a - t / 2) (t / 2) (by linarith) (half_pos ht) x
  simpa only [sub_add_cancel, Function.comp_apply, id_eq] using he.symm

/-- Genuine CK transports the row derivative to the original orbit's right derivative at zero. -/
theorem hasRightDerivative_row (t : ℝ) (ht : 0 < t) (x : X) :
    HeatGeneratorMaximality.HasRightDerivative μ p hp hn hmass hsym r C hu
      (row t ht x) (rowDerivative μ p hp hn hmass hsym r C hu hc hCK t ht x) := by
  have hd := (hasDerivAt_curve μ p hp hn hmass hsym r C hu hc hCK t ht x).scomp_of_eq 0
    ((hasDerivAt_id (0 : ℝ)).const_add t) (by simp)
  simp only [one_smul] at hd
  apply hd.hasDerivWithinAt.congr_of_mem
  · intro a ha
    change P a (row t ht x) = curve μ p hp hsym hCK x (t + a)
    by_cases ha0 : a = 0
    · subst a
      rw [HeatL2Decay.evolution_zero, ContinuousLinearMap.id_apply, add_zero,
        curve_pos μ p hp hsym hCK x t ht]
    · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      rw [curve_pos μ p hp hsym hCK x (t + a) (add_pos ht ha')]
      simpa only [add_comm] using
        InverseHeatRows.evolution_row μ p hp hn hmass hsym r C hu hCK a t ha' ht x
  · exact le_rfl

/-- Positive-time rows and their strong derivatives lie in the entire original heat graph. -/
theorem mem_generator_graph (t : ℝ) (ht : 0 < t) (x : X) :
    (row t ht x, rowDerivative μ p hp hn hmass hsym r C hu hc hCK t ht x) ∈
      (HeatGeneratorMaximality.operator μ p hp hn hmass hsym r C hu hCK hc).graph :=
  (HeatGeneratorMaximality.mem_graph_iff μ p hp hn hmass hsym r C hu hCK hc _).mpr
    (hasRightDerivative_row μ p hp hn hmass hsym r C hu hc hCK t ht x)

/-- The strong L² derivative represents the scalar heat time derivative almost everywhere. -/
theorem rowDerivative_ae (t : ℝ) (ht : 0 < t) (x : X) :
    (rowDerivative μ p hp hn hmass hsym r C hu hc hCK t ht x : X → ℝ) =ᵐ[μ]
      (fun z ↦ deriv (fun a : ℝ ↦ p a x z) t) := by
  let h : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hh : ∀ n, 0 < h n := fun n ↦ by dsimp [h]; positivity
  have hlim : Tendsto h atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall hh⟩
  let q : ℕ → Lp ℝ 2 μ := fun n ↦
    (h n)⁻¹ • (curve μ p hp hsym hCK x (t + h n) - curve μ p hp hsym hCK x t)
  have hq : Tendsto q atTop
      (𝓝 (rowDerivative μ p hp hn hmass hsym r C hu hc hCK t ht x)) :=
    (hasDerivAt_curve μ p hp hn hmass hsym r C hu hc hCK t ht x).tendsto_slope_zero_right.comp hlim
  have heach (n : ℕ) : ∀ᵐ z ∂μ,
      q n z = (h n)⁻¹ * (p (t + h n) x z - p t x z) := by
    filter_upwards [Lp.coeFn_smul (h n)⁻¹
      (curve μ p hp hsym hCK x (t + h n) - curve μ p hp hsym hCK x t),
      Lp.coeFn_sub (curve μ p hp hsym hCK x (t + h n)) (curve μ p hp hsym hCK x t),
      HeatRows.row_ae μ p hp hsym hCK (t + h n) (add_pos ht (hh n)) x,
      HeatRows.row_ae μ p hp hsym hCK t ht x] with z hsm hsub ha hb
    change ((h n)⁻¹ • (curve μ p hp hsym hCK x (t + h n) -
      curve μ p hp hsym hCK x t) : Lp ℝ 2 μ) z = _
    rw [hsm, Pi.smul_apply, hsub, Pi.sub_apply, smul_eq_mul,
      curve_pos μ p hp hsym hCK x (t + h n) (add_pos ht (hh n)),
      curve_pos μ p hp hsym hCK x t ht, ha, hb]
  apply (NestedL2Sections.ae_eq_of_L2_limit μ q
    (rowDerivative μ p hp hn hmass hsym r C hu hc hCK t ht x)
    (fun z ↦ deriv (fun a : ℝ ↦ p a x z) t) hq ?_).symm
  filter_upwards [ae_all_iff.mpr heach] with z hz
  have hd := (HeatKernelTimeDerivative.hasDerivAt_kernel μ p hp hn hmass hsym r C hu hc hCK
    (t / 4) (by linarith) x z t (by linarith)).differentiableAt.hasDerivAt
  simpa only [smul_eq_mul] using
    (hd.tendsto_slope_zero_right.comp hlim).congr' (Eventually.of_forall (fun n ↦ (hz n).symm))


/-- Differentiating genuine row pairings gives the original time derivative at the summed time. -/
theorem inner_rowDerivative (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x z : X) :
    inner ℝ (rowDerivative μ p hp hn hmass hsym r C hu hc hCK a ha x) (row b hb z) =
      deriv (fun t : ℝ ↦ p t x z) (a + b) := by
  let L : Lp ℝ 2 μ →L[ℝ] ℝ := innerSL ℝ (row b hb z)
  have hd := L.hasFDerivAt.comp_hasDerivAt a
    (hasDerivAt_curve μ p hp hn hmass hsym r C hu hc hCK a ha x)
  have hd' : HasDerivAt (fun u : ℝ ↦ p (u + b) x z)
      (inner ℝ (row b hb z) (rowDerivative μ p hp hn hmass hsym r C hu hc hCK a ha x)) a := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds ha] with u hu'
    change p (u + b) x z = inner ℝ (row b hb z) (curve μ p hp hsym hCK x u)
    rw [curve_pos μ p hp hsym hCK x u hu', real_inner_comm]
    exact (HeatKernelTimeDerivative.inner_rows μ p hp hsym hCK u b hu' hb x z).symm
  have hk := (HeatKernelTimeDerivative.hasDerivAt_kernel μ p hp hn hmass hsym r C hu hc hCK
    ((a + b) / 4) (by linarith) x z (a + b) (by linarith)).differentiableAt.hasDerivAt
  have hk' := hk.comp a ((hasDerivAt_id a).add_const b)
  simp only [mul_one] at hk'
  rw [real_inner_comm]
  exact hd'.unique hk'

end BCCK.HeatRowGenerator

namespace BCCK.SourceHeatRowGenerator

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)

local notation "hc" => SourceHeatGeneratorIdentification.orbitContinuous μ p
  k.measurable k.nonneg k.mass k.symmetric r C hu s
local notation "row" => HeatRows.row μ p k.measurable k.symmetric k.chapman
local notation "D" => HeatRowGenerator.rowDerivative μ p k.measurable k.nonneg k.mass
  k.symmetric r C hu hc k.chapman

/-- Every original positive-time heat row belongs to the full given unbounded-generator graph. -/
theorem mem_graph (t : ℝ) (ht : 0 < t) (x : X) :
    (row t ht x, D t ht x) ∈ s.generator.graph := by
  rw [← SourceHeatGeneratorIdentification.generator_graph_eq μ p k.measurable k.nonneg
    k.mass k.symmetric r C hu s k.chapman]
  exact HeatRowGenerator.mem_generator_graph μ p k.measurable k.nonneg k.mass k.symmetric
    r C hu hc k.chapman t ht x

include hu in
/-- Literal source generator domain membership, derived from the actual positive-time orbit. -/
theorem mem_domain (t : ℝ) (ht : 0 < t) (x : X) : row t ht x ∈ s.generator.domain :=
  LinearPMap.mem_domain_of_mem_graph (mem_graph μ p k r C hu s t ht x)

/-- The entire original generator value is the actual strong row derivative. -/
theorem generator_eq (t : ℝ) (ht : 0 < t) (x : X) :
    s.generator ⟨row t ht x, mem_domain μ p k r C hu s t ht x⟩ = D t ht x := by
  obtain ⟨u, hu', hv⟩ := (LinearPMap.mem_graph_iff _).mp (mem_graph μ p k r C hu s t ht x)
  exact (congrArg s.generator (Subtype.ext hu'.symm)).trans hv

/-- The given generator has the literal scalar heat derivative as its a.e. representative. -/
theorem generator_ae (t : ℝ) (ht : 0 < t) (x : X) :
    (s.generator ⟨row t ht x, mem_domain μ p k r C hu s t ht x⟩ : X → ℝ) =ᵐ[μ]
      (fun z ↦ deriv (fun a : ℝ ↦ p a x z) t) := by
  rw [generator_eq μ p k r C hu s t ht x]
  exact HeatRowGenerator.rowDerivative_ae μ p k.measurable k.nonneg k.mass k.symmetric
    r C hu hc k.chapman t ht x

/-- Exact source Delta-row pairing identity on the actual unbounded generator domain. -/
theorem derivative_eq_generator_pairing (t : ℝ) (ht : 0 < t) (x z : X) :
    deriv (fun a : ℝ ↦ p a x z) t =
      inner ℝ (s.generator ⟨row (t / 2) (half_pos ht) x,
        mem_domain μ p k r C hu s (t / 2) (half_pos ht) x⟩)
        (row (t / 2) (half_pos ht) z) := by
  rw [generator_eq μ p k r C hu s]
  simpa only [add_halves] using
    (HeatRowGenerator.inner_rowDerivative μ p k.measurable k.nonneg k.mass k.symmetric
      r C hu hc k.chapman (t / 2) (t / 2) (half_pos ht) (half_pos ht) x z).symm

end BCCK.SourceHeatRowGenerator
