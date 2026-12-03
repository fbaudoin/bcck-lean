module

public import BCCK.SourceBallKilledEvolution
public import BCCK.BallKilledObservableZero
public import BCCK.L2ProjectedTests
public import BCCK.HeatLowerFiniteBalls
/-! # Actual strong continuity of the original killed L² evolution

Finite ball mass follows from the original heat lower bound and unit row law.
Actual completed-path observable convergence, finite-ball projected continuous
tests, genuine pairing DCT and contraction derive the strong limit E_t f → Qf.
Actual CK then gives continuous orbits at every nonnegative time. Here E_0=Q is
the ball projection, so an identity at zero belongs on the ball-supported state
space. No killed symmetry, global finite mass, local compactness, target C0
premise or canonical part-form energy-domain identification is assumed.
-/

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction
noncomputable section
namespace BCCK.SourceBallKilledC0
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (hc : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun s : ℝ≥0 ↦ B s ω))
  (r dw c C : ℝ) (hdw : 1 < dw) (hcv : 0 < c) (hCv : 0 < C)
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (hlower : ∀ s > 0, ∀ x y,
    c * s ^ (-r) * Real.exp (-(C * (dist x y ^ dw / s) ^ (1 / (dw - 1)))) ≤ p s x y)
  (hupper : ∀ s > 0, ∀ x y,
    p s x y ≤ C * s ^ (-r) * Real.exp (-(c * (dist x y ^ dw / s) ^ (1 / (dw - 1)))))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x) (z : X) (R : ℝ)

local notation "κ" =>
  SourceBallKilledSemigroup.kernel μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp z R
local notation "E" =>
  SourceBallKilledEvolution.evolution μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp hsym z R
local notation "Q" => L2SetProjection.operator μ (Metric.ball z R) Metric.isOpen_ball.measurableSet

include hdw hcv hCv hlaw hlower in
omit [BorelSpace X] [SecondCountableTopology X] [SFinite μ] in
theorem ball_lt_top : μ (Metric.ball z R) < ∞ :=
  HeatLowerFiniteBalls.ball_lt_top μ p r dw c C hdw hcv hCv
    (SourceBallKilledL2.row_mass μ p P B hlaw 1 (by norm_num)) hlower z R

def test (g : X →ᵇ ℝ) : Lp ℝ 2 μ :=
  L2ProjectedTests.test μ (Metric.ball z R) Metric.isOpen_ball.measurableSet
    (ball_lt_top μ p P B r dw c C hdw hcv hCv hlaw hlower z R).ne g

local notation "V" => test μ p P B r dw c C hdw hcv hCv hlaw hlower z R

omit [SecondCountableTopology X] [SFinite μ] in
theorem test_ae (g : X →ᵇ ℝ) :
    (V g : X → ℝ) =ᵐ[μ] (Metric.ball z R).indicator (g : X → ℝ) :=
  L2ProjectedTests.test_ae μ (Metric.ball z R) Metric.isOpen_ball.measurableSet
    (ball_lt_top μ p P B r dw c C hdw hcv hCv hlaw hlower z R).ne g

omit [SFinite μ] in
theorem tendsto_observable (g : X →ᵇ ℝ) (x : X) :
    Tendsto (fun t : ℝ≥0 ↦ ∫ y, g y ∂κ t x) (𝓝 0)
      (𝓝 ((Metric.ball z R).indicator (g : X → ℝ) x)) :=
  BallKilledObservableZero.tendsto_integral (P x) ℱ B hadapt (hc x) x
    (SourceBallKilledSemigroup.startsAt μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper x) z R g

omit [SFinite μ] in
theorem norm_observable (g : X →ᵇ ℝ) (t : ℝ≥0) (x : X) : ‖∫ y, g y ∂κ t x‖ ≤ ‖g‖ :=
  BallKilledObservableZero.norm_integral_le (P x) ℱ B hadapt z R g t

theorem test_action (g : X →ᵇ ℝ) (t : ℝ≥0) :
    (E t (V g) : X → ℝ) =ᵐ[μ] fun x ↦ ∫ y, g y ∂κ t x := by
  by_cases ht : 0 < t
  · filter_upwards [SourceBallKilledEvolution.evolution_ae μ p P ℱ B hadapt hsmp hc
      r dw c C hdw hcv hCv hlaw hlower hupper hp hsym z R t (V g)] with x hx
    rw [hx]
    apply integral_congr_ae
    have hrep := (SourceBallKilledL2.row_absolutelyContinuous μ p P ℱ B hadapt hsmp hc
      r dw c C hdw hcv hCv hlaw hlower hupper hp z R t ht x).ae_eq
        (test_ae μ p P B r dw c C hdw hcv hCv hlaw hlower z R g)
    have hball : ∀ᵐ y ∂κ t x, y ∈ Metric.ball z R := by
      rw [ae_iff]
      exact BallKilledLaw.outside_eq_zero (P x) ℱ B hadapt z R t
    filter_upwards [hrep, hball] with y hy hball
    rw [hy, Set.indicator_of_mem hball]
  · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) (zero_le : 0 ≤ t)
    subst t
    rw [SourceBallKilledEvolution.evolution_zero]
    change (Q (V g) : X → ℝ) =ᵐ[μ] _
    have hQ : Q (V g) = V g :=
      L2ProjectedTests.projection_test μ (Metric.ball z R) Metric.isOpen_ball.measurableSet
        (ball_lt_top μ p P B r dw c C hdw hcv hCv hlaw hlower z R).ne g
    rw [hQ]
    filter_upwards [test_ae μ p P B r dw c C hdw hcv hCv hlaw hlower z R g] with x hx
    rw [hx, SourceBallKilledSemigroup.zero μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp z R x]
    by_cases hxS : x ∈ Metric.ball z R <;>
      simp only [Set.indicator_apply, hxS, ite_true, ite_false, integral_dirac,
        integral_zero_measure]

omit [SFinite μ] in
theorem integral_pair_tendsto (g : X →ᵇ ℝ) :
    Tendsto (fun t : ℝ≥0 ↦ ∫ x, (Metric.ball z R).indicator (g : X → ℝ) x *
      (∫ y, g y ∂κ t x) ∂μ) (𝓝 0)
      (𝓝 (∫ x, (Metric.ball z R).indicator (g : X → ℝ) x *
        (Metric.ball z R).indicator (g : X → ℝ) x ∂μ)) := by
  have hS : MeasurableSet (Metric.ball z R) := Metric.isOpen_ball.measurableSet
  have : IsFiniteMeasure (μ.restrict (Metric.ball z R)) := isFiniteMeasure_restrict.mpr
    (ball_lt_top μ p P B r dw c C hdw hcv hCv hlaw hlower z R).ne
  apply tendsto_integral_filter_of_dominated_convergence
    ((Metric.ball z R).indicator (fun _ : X ↦ ‖g‖ ^ 2))
  · apply Eventually.of_forall
    intro t
    have hg : StronglyMeasurable (g : X → ℝ) := g.continuous.stronglyMeasurable
    have hk : StronglyMeasurable (fun x ↦ ∫ y, g y ∂κ t x) := hg.integral_kernel
    exact (g.continuous.measurable.indicator hS).aestronglyMeasurable.mul hk.aestronglyMeasurable
  · apply Eventually.of_forall
    intro t
    apply Eventually.of_forall
    intro x
    by_cases hxS : x ∈ Metric.ball z R
    · rw [Set.indicator_of_mem hxS, Set.indicator_of_mem hxS, norm_mul, pow_two]
      exact mul_le_mul (g.norm_coe_le_norm x)
        (norm_observable μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
          hlaw hlower hupper hp z R g t x) (norm_nonneg _) (norm_nonneg _)
    · simp only [Set.indicator_apply, hxS, ite_false, zero_mul, norm_zero, le_refl]
  · rw [integrable_indicator_iff hS]
    exact integrable_const _
  · exact Eventually.of_forall (fun x ↦
      (tendsto_observable μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
        hlaw hlower hupper hp z R g x).const_mul _)

theorem inner_tendsto (g : X →ᵇ ℝ) :
    Tendsto (fun t : ℝ≥0 ↦ inner ℝ (V g) (E t (V g))) (𝓝 0) (𝓝 (‖V g‖ ^ 2)) := by
  have hnorm : (∫ x, (Metric.ball z R).indicator (g : X → ℝ) x *
      (Metric.ball z R).indicator (g : X → ℝ) x ∂μ) = ‖V g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [test_ae μ p P B r dw c C hdw hcv hCv hlaw hlower z R g] with x hx
    rw [hx]
  rw [← hnorm]
  apply (integral_pair_tendsto μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp z R g).congr'
  apply Eventually.of_forall
  intro t
  dsimp only
  rw [PAM.L2Pairing.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [test_ae μ p P B r dw c C hdw hcv hCv hlaw hlower z R g,
    test_action μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp hsym z R g t] with x hx ht
  rw [hx, ht]

theorem norm_apply_le (t : ℝ≥0) (u : Lp ℝ 2 μ) : ‖E t u‖ ≤ ‖u‖ := by
  calc
    _ ≤ ‖E t‖ * ‖u‖ := (E t).le_opNorm u
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right
      (SourceBallKilledEvolution.norm_evolution_le μ p P ℱ B hadapt hsmp hc r dw c C
        hdw hcv hCv hlaw hlower hupper hp hsym z R t) (norm_nonneg _)
    _ = _ := one_mul _

theorem tendsto_test (g : X →ᵇ ℝ) :
    Tendsto (fun t : ℝ≥0 ↦ E t (V g)) (𝓝 0) (𝓝 (V g)) := by
  let v := V g
  have hb : ∀ t : ℝ≥0, ‖E t v - v‖ ^ 2 ≤ 2 * (‖v‖ ^ 2 - inner ℝ v (E t v)) := by
    intro t
    rw [norm_sub_sq_real, real_inner_comm (E t v) v]
    have hh := norm_apply_le μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp hsym z R t v
    nlinarith [norm_nonneg (E t v), norm_nonneg v]
  have hlim := ((tendsto_const_nhds (x := ‖v‖ ^ 2)).sub
    (inner_tendsto μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp hsym z R g)).const_mul 2
  simp only [v, sub_self, mul_zero] at hlim
  have hsq : Tendsto (fun t : ℝ≥0 ↦ ‖E t v - v‖ ^ 2) (𝓝 0) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun _ ↦ sq_nonneg _)) (Eventually.of_forall hb) hlim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _),
    Real.sqrt_zero] using hh

theorem tendsto_projection (u : Lp ℝ 2 μ) :
    Tendsto (fun t : ℝ≥0 ↦ E t u) (𝓝 0) (𝓝 (Q u)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g, hg⟩ := L2ProjectedTests.exists_test_norm_sub_lt μ (Metric.ball z R)
    Metric.isOpen_ball.measurableSet
    (ball_lt_top μ p P B r dw c C hdw hcv hCv hlaw hlower z R).ne u (ε / 3) (by positivity)
  have hs := Metric.tendsto_nhds.mp
    (tendsto_test μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp hsym z R g) (ε / 3) (by positivity)
  filter_upwards [hs] with t ht
  rw [dist_eq_norm] at ht ⊢
  have habs := SourceBallKilledEvolution.evolution_comp μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper hp hsym z R t 0
  simp only [SourceBallKilledEvolution.evolution_zero, add_zero] at habs
  have he : E t (Q u) = E t u := congrArg (fun T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ ↦ T u) habs
  rw [← he]
  have hLip : ‖E t (Q u) - E t (V g)‖ ≤ ‖Q u - V g‖ := by
    rw [← map_sub]
    exact norm_apply_le μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp hsym z R t (Q u - V g)
  calc
    _ ≤ ‖E t (Q u) - E t (V g)‖ + ‖E t (V g) - Q u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖Q u - V g‖ + (‖E t (V g) - V g‖ + ‖V g - Q u‖) :=
      add_le_add hLip (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ < ε := by
      rw [norm_sub_rev (V g) (Q u)]
      change ‖Q u - V g‖ < ε / 3 at hg
      linarith

theorem norm_sub_le_of_le (s t : ℝ≥0) (hst : s ≤ t) (u : Lp ℝ 2 μ) :
    ‖E t u - E s u‖ ≤ ‖E (t - s) u - Q u‖ := by
  have he := congrArg (fun T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ ↦ T u)
    (SourceBallKilledEvolution.evolution_comp μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp hsym z R s (t - s))
  have he' : E s (E (t - s) u) = E t u := by
    simpa only [ContinuousLinearMap.comp_apply, add_tsub_cancel_of_le hst] using he
  have hq := congrArg (fun T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ ↦ T u)
    (SourceBallKilledEvolution.evolution_comp μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp hsym z R s 0)
  have hq' : E s (Q u) = E s u := by
    simpa only [ContinuousLinearMap.comp_apply, SourceBallKilledEvolution.evolution_zero,
      add_zero] using hq
  calc
    _ = ‖E s (E (t - s) u - Q u)‖ := by rw [map_sub, he', hq']
    _ ≤ _ := norm_apply_le μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp hsym z R s _

theorem continuous_orbit (u : Lp ℝ 2 μ) : Continuous (fun t : ℝ≥0 ↦ E t u) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have harg : Tendsto (fun s : ℝ≥0 ↦ (s - t) + (t - s)) (𝓝 t) (𝓝 0) := by
    have hh : Continuous (fun s : ℝ≥0 ↦ (s - t) + (t - s)) :=
      (continuous_id.sub continuous_const).add (continuous_const.sub continuous_id)
    simpa only [tsub_self, add_zero] using hh.tendsto t
  have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp
    ((tendsto_projection μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp hsym z R u).comp harg)
  apply squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) _ hnorm
  apply Eventually.of_forall
  intro s
  by_cases hst : t ≤ s
  · simpa only [Function.comp_def, tsub_eq_zero_of_le hst, add_zero] using
      norm_sub_le_of_le μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
        hlaw hlower hupper hp hsym z R t s hst u
  · have hst' : s ≤ t := le_of_not_ge hst
    have hh := norm_sub_le_of_le μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp hsym z R s t hst' u
    simpa only [Function.comp_def, tsub_eq_zero_of_le hst', zero_add, norm_sub_rev] using hh

end BCCK.SourceBallKilledC0
