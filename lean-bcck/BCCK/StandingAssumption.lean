module
public import BCCK.SourceStandingHeatHarnackApplication
public import BCCK.SourceHeatGeneratorIdentification
public import BCCK.SourceStrongMarkovData
public import BCCK.DiffusionInitialState
public import BCCK.Parameters

/-! # The standing assumption of the paper

`StandingAssumption X A V` is Assumption 2.1 (`hyp:dirichlet-form`) of the revised manuscript.
Here `X` is the state space, `A` the sample space of the diffusion and `V` the form domain
with its shifted inner product `E(u,v) + ⟨u,v⟩`.

Three clauses of the paper are not fields, so the theorems hold slightly more generally.
Unboundedness and stochastic completeness follow from the fields: the first from the two
volume bounds, the second because the transition laws are probability measures. The geodesic
property and local compactness are not used. Completeness of `X` is required only by the
statements that use it, through `[CompleteSpace X]`.

Symmetry, unit mass and the Chapman–Kolmogorov identity of the heat kernel are derived in
`StandingAssumption.heat`; they are not assumed.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace BCCK

/-- Assumption 2.1 of the paper. -/
structure StandingAssumption (X A V : Type*) [MetricSpace X] [MeasurableSpace X]
    [mA : MeasurableSpace A] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] where
  /-- The reference measure. -/
  μ : Measure X
  /-- The volume exponent `d_h`. -/
  dh : ℝ
  /-- The walk dimension `d_w`. -/
  dw : ℝ
  dh_pos : 0 < dh
  two_le_dw : 2 ≤ dw
  /-- Lower volume constant. -/
  cμ : ℝ
  /-- Upper volume constant. -/
  Cμ : ℝ
  cμ_pos : 0 < cμ
  Cμ_pos : 0 < Cμ
  /-- (i) Ahlfors regularity, lower bound. -/
  volume_lower : ∀ x : X, ∀ R : ℝ, 0 < R →
    ENNReal.ofReal (cμ * R ^ dh) ≤ μ (Metric.ball x R)
  /-- (i) Ahlfors regularity, upper bound. -/
  volume_upper : ∀ x : X, ∀ R : ℝ, 0 < R →
    μ (Metric.ball x R) ≤ ENNReal.ofReal (Cμ * R ^ dh)
  /-- The heat kernel; only its values at positive times matter. -/
  p : ℝ → X → X → ℝ
  /-- (iv) Joint continuity on `(0,∞) × X × X`. -/
  p_continuous : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1}
  /-- Smaller constant in the sub-Gaussian estimates. -/
  cp : ℝ
  /-- Larger constant in the sub-Gaussian estimates. -/
  Cp : ℝ
  cp_pos : 0 < cp
  Cp_pos : 0 < Cp
  /-- (iv) Sub-Gaussian lower bound. -/
  p_lower : ∀ t > 0, ∀ x y, cp * t ^ (-dh / dw) *
    Real.exp (-(Cp * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y
  /-- (iv) Sub-Gaussian upper bound. -/
  p_upper : ∀ t > 0, ∀ x y, p t x y ≤ Cp * t ^ (-dh / dw) *
    Real.exp (-(cp * (dist x y ^ dw / t) ^ (1 / (dw - 1))))
  /-- The semigroup on `L²(X,μ)`, its self-adjoint generator, and the kernel representation. -/
  semigroup : SourceHeatKernelProperties.SemigroupData μ p
  /-- Inclusion of the form domain in `L²(X,μ)`. -/
  form : V →L[ℝ] Lp ℝ 2 μ
  /-- The form is a Dirichlet form. -/
  dirichlet : SourceDirichletFormContract.Dirichlet μ form
  /-- (ii) The form is regular. -/
  regular : SourceDirichletFormContract.Regular μ form
  /-- (ii) The form is strongly local. -/
  stronglyLocal : SourceDirichletFormContract.StronglyLocal μ form
  /-- The generator of the semigroup is the generator of the form. -/
  associated : ∀ f a : Lp ℝ 2 μ,
    (f, a) ∈ semigroup.generator.graph ↔ ClosedFormAssociation.WeakGraph form f a
  /-- (v) The law of the diffusion started at each point. -/
  law : X → Measure A
  law_probability : ∀ x, IsProbabilityMeasure (law x)
  /-- (v) The diffusion. -/
  path : ℝ≥0 → A → X
  measurable_path : Measurable (Function.uncurry path)
  /-- (v) The filtration of the diffusion. -/
  filtration : Filtration ℝ≥0 mA
  adapted_path : Adapted filtration path
  /-- (v) The transition density is the heat kernel. -/
  transition : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ E : Set X, MeasurableSet E →
    (law x).real (path t ⁻¹' E) = ∫ y in E, p t x y ∂μ
  /-- (v) The strong Markov property. -/
  strongMarkov : StrongMarkovStateProperty.FiniteStoppingConditional law filtration path
  /-- (v) Continuity of the sample paths. -/
  continuous_path : ∀ x, ∀ᵐ ω ∂law x, Continuous (fun t ↦ path t ω)

namespace StandingAssumption

variable {X A V : Type*} [MetricSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  [mA : MeasurableSpace A] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (S : StandingAssumption X A V)

instance isProbabilityMeasure_law (x : X) : IsProbabilityMeasure (S.law x) :=
  S.law_probability x

instance sigmaFinite : SigmaFinite S.μ :=
  AhlforsMeasure.sigmaFinite (Classical.arbitrary X) S.dh S.Cμ S.volume_upper

include S in
theorem secondCountable : SecondCountableTopology X :=
  AhlforsSeparability.secondCountable_of_ahlfors (Classical.arbitrary X) S.dh S.cμ S.Cμ
    S.cμ_pos S.volume_lower S.volume_upper

omit [Nonempty X] [BorelSpace X] in
theorem one_lt_dw : 1 < S.dw := lt_of_lt_of_le one_lt_two S.two_le_dw

omit [Nonempty X] [BorelSpace X] in
theorem dw_pos : 0 < S.dw := zero_lt_one.trans S.one_lt_dw

omit [Nonempty X] [BorelSpace X] in
theorem dw_mul_ratio : S.dw * (S.dh / S.dw) = S.dh := by
  have h : S.dw ≠ 0 := S.dw_pos.ne'
  field_simp

/-- The diffusion in the form used by the heat kernel modules. -/
def process : SourceHeatKernelProperties.TransitionData S.μ S.p A :=
  SourceStrongMarkovData.transitionData_of_joint S.μ S.p S.law S.filtration S.path
    S.measurable_path S.transition S.strongMarkov

/-- The heat kernel, extended by zero to nonpositive times. -/
abbrev kernel : ℝ → X → X → ℝ := PositiveTimeHeat.zeroExtend S.p

omit [Nonempty X] [BorelSpace X] in
theorem kernel_of_pos {t : ℝ} (ht : 0 < t) (x y : X) : S.kernel t x y = S.p t x y :=
  PositiveTimeHeat.zeroExtend_of_pos S.p ht x y

/-- Measurability, nonnegativity, symmetry, unit mass and Chapman–Kolmogorov identity of the
heat kernel, derived from the standing assumption. -/
theorem heat : SourceHeatKernelProperties.Properties S.μ S.kernel :=
  SourceHeatKernelProperties.of_source_components S.μ (Classical.arbitrary X) S.dh S.dw
    S.cμ S.Cμ S.cμ_pos S.volume_lower S.volume_upper S.p S.p_continuous S.cp S.Cp
    S.cp_pos S.Cp_pos S.p_lower S.p_upper S.semigroup S.process

/-- The same semigroup, represented by the extended kernel. -/
def heatSemigroup : SourceHeatKernelProperties.SemigroupData S.μ S.kernel :=
  SourceHeatGeneratorIdentification.zeroExtendData S.μ S.p S.semigroup

omit [Nonempty X] [BorelSpace X] in
theorem kernel_continuousOn :
    ContinuousOn (fun a : ℝ × (X × X) ↦ S.kernel a.1 a.2.1 a.2.2) {a | 0 < a.1} :=
  S.p_continuous.congr (fun _ ha ↦ PositiveTimeHeat.zeroExtend_of_pos S.p ha _ _)

omit [Nonempty X] [BorelSpace X] in
theorem kernel_transition (t : ℝ≥0) (ht : 0 < t) (x : X) (E : Set X) (hE : MeasurableSet E) :
    (S.law x).real (S.path t ⁻¹' E) = ∫ y in E, S.kernel t x y ∂S.μ := by
  rw [S.transition t ht x E hE]
  refine setIntegral_congr_fun hE (fun y _ ↦ ?_)
  exact (S.kernel_of_pos (NNReal.coe_pos.mpr ht) x y).symm

omit [Nonempty X] [BorelSpace X] in
theorem kernel_lower (t : ℝ) (ht : 0 < t) (x y : X) :
    S.cp * t ^ (-(S.dh / S.dw)) *
      Real.exp (-(S.Cp * (dist x y ^ S.dw / t) ^ (1 / (S.dw - 1)))) ≤ S.kernel t x y := by
  have h := S.p_lower t ht x y
  rw [neg_div] at h
  exact h.trans_eq (S.kernel_of_pos ht x y).symm

omit [Nonempty X] [BorelSpace X] in
theorem kernel_upper (t : ℝ) (ht : 0 < t) (x y : X) :
    S.kernel t x y ≤ S.Cp * t ^ (-(S.dh / S.dw)) *
      Real.exp (-(S.cp * (dist x y ^ S.dw / t) ^ (1 / (S.dw - 1)))) := by
  have h := S.p_upper t ht x y
  rw [neg_div] at h
  exact (S.kernel_of_pos ht x y).trans_le h

omit [Nonempty X] [BorelSpace X] in
theorem kernel_uniform (t : ℝ) (ht : 0 < t) (x y : X) :
    S.kernel t x y ≤ S.Cp * t ^ (-(S.dh / S.dw)) :=
  SubGaussianKernelBounds.uniform_upper S.kernel (S.dh / S.dw) S.dw S.cp S.Cp S.cp_pos.le
    S.Cp_pos.le S.kernel_upper t ht x y

omit [Nonempty X] [BorelSpace X] in
theorem kernel_diagonal (t : ℝ) (ht : 0 < t) (x : X) :
    S.kernel t x x ≤ S.Cp * t ^ (-(S.dh / S.dw)) := S.kernel_uniform t ht x x

omit [Nonempty X] [BorelSpace X] in
theorem ratio_lt_one (hrec : S.dh < S.dw) : S.dh / S.dw < 1 :=
  (div_lt_one S.dw_pos).mpr hrec

omit [Nonempty X] [BorelSpace X] in
theorem kernel_pos (t : ℝ) (ht : 0 < t) (x y : X) : 0 < S.kernel t x y :=
  (mul_pos (mul_pos S.cp_pos (Real.rpow_pos_of_pos ht _)) (Real.exp_pos _)).trans_le
    (S.kernel_lower t ht x y)

omit [Nonempty X] [BorelSpace X] in
theorem strongMarkov_state :
    StrongMarkovStateProperty.FiniteStoppingState S.law S.filtration S.path :=
  StrongMarkovStateProperty.finiteStoppingState_of_joint S.law S.filtration S.path
    S.measurable_path S.strongMarkov

omit [Nonempty X] in
/-- The diffusion started at `x` is at `x` at time zero. -/
theorem startsAt (x : X) : ∀ᵐ ω ∂S.law x, S.path 0 ω = x :=
  DiffusionInitialState.startsAt_ae S.μ S.p S.process (S.dh / S.dw) S.dw S.cp S.Cp
    S.one_lt_dw S.cp_pos S.Cp_pos (by simpa only [neg_div] using S.p_lower)
    (by simpa only [neg_div] using S.p_upper) x (S.continuous_path x)

omit [Nonempty X] [BorelSpace X] in
/-- The two inequalities on `α` in the form used by the analytic estimates. -/
theorem admissible_range {α : ℝ} (hadm : Parameters.Admissible S.dh S.dw α) :
    2 * α < S.dh / S.dw ∧ 0 < 1 + 2 * α - S.dh / S.dw :=
  have h := (Parameters.admissible_iff S.dw_pos).mp hadm
  ⟨h.2.1, sub_pos.mpr h.2.2⟩

/-- The standing assumption implies the weak Bakry–Émery condition for some exponent. -/
theorem exists_weakBakryEmery [CompleteSpace X] :
    ∃ κ C : ℝ, 0 < κ ∧ κ < 1 ∧ 0 < C ∧
      HeatSpatialSmoothing.WeakBakryEmery S.μ S.kernel κ S.dw C := by
  obtain ⟨κ, C, h₁, h₂, h₃, h⟩ := SourceStandingHeatHarnackApplication.source S.μ
    (Classical.arbitrary X) S.dh S.dw S.cμ S.Cμ S.dh_pos S.two_le_dw S.cμ_pos S.volume_lower
    S.volume_upper S.p S.p_continuous S.cp S.Cp S.cp_pos S.Cp_pos S.p_lower S.p_upper
    S.semigroup S.process S.adapted_path S.strongMarkov_state S.continuous_path
    S.form S.dirichlet S.regular S.stronglyLocal S.associated
  refine ⟨κ, C, h₁, h₂, h₃, ?_⟩
  intro t ht f hf x y
  have e (z : X) : HeatSpatialSmoothing.average S.μ S.kernel t f z =
      HeatSpatialSmoothing.average S.μ S.p t f z := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    exact congrArg (fun a ↦ a * f y) (S.kernel_of_pos ht z y)
  rw [e x, e y]
  exact h t ht f hf x y

end StandingAssumption
end BCCK
