module
public import BCCK.HeatApproxIdentity
public import BCCK.HeatL2Decay
public import BCCK.AhlforsSeparability
public import BCCK.SubGaussianKernelBounds
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! # Strong continuity at zero of the actual original-space heat operators

The pointwise approximate identity gives convergence of the actual Hilbert
pairing on integrable bounded continuous tests by dominated convergence.
Actual contraction then gives norm convergence, and compact-support density
extends the result to every original L² class. Source measure regularity is
derived from the original Ahlfors geometry, rather than assumed as Radon data.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology CompactlySupported
noncomputable section
namespace BCCK.HeatL2C0

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) => p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))

include hn hmass
omit [BorelSpace X] [SFinite μ] in
/-- Actual nonnegative unit heat rows preserve a genuine bounded input's uniform bound. -/
theorem norm_integral_le (f : BoundedContinuousFunction X ℝ) (t : ℝ) (ht : 0 < t) (x : X) :
    ‖∫ y, p t x y * f y ∂μ‖ ≤ ‖f‖ := by
  have hi := HeatTailDilation.row_integrable p μ hmass t ht x
  have hh := norm_integral_le_of_norm_le (hi.const_mul ‖f‖)
    (ae_of_all μ fun y => show ‖p t x y * f y‖ ≤ ‖f‖ * p t x y from by
      rw [norm_mul, Real.norm_eq_abs (p t x y), abs_of_nonneg (hn t ht x y)]
      calc
        _ ≤ p t x y * ‖f‖ := mul_le_mul_of_nonneg_left (f.norm_coe_le_norm y) (hn t ht x y)
        _ = _ := mul_comm _ _)
  simpa [integral_const_mul, hmass t ht x] using hh

include hp hn hmass
/-- Genuine dominated convergence of the original heat pairing on integrable bounded continuous tests. -/
theorem integral_pair_tendsto
    (htail : ∀ R > 0, ∀ x, Tendsto (fun t => HeatTailDilation.tail p μ t x R) (𝓝[>] 0) (𝓝 0))
    (f : BoundedContinuousFunction X ℝ) (hfi : Integrable (f : X → ℝ) μ) :
    Tendsto (fun t => ∫ x, f x * (∫ y, p t x y * f y ∂μ) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ x, f x * f x ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖ * ‖f‖)
  · filter_upwards with t
    have hpt : Measurable (fun q : X × X => p t q.1 q.2) :=
      hp.comp (measurable_const.prodMk measurable_id)
    have hm : Measurable (fun q : X × X => p t q.1 q.2 * f q.2) :=
      hpt.mul (f.continuous.measurable.comp measurable_snd)
    exact f.continuous.aestronglyMeasurable.mul hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact ae_of_all μ fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_integral_le μ p hn hmass f t ht x) (norm_nonneg _)
  · exact hfi.norm.mul_const ‖f‖
  · exact ae_of_all μ fun x => (HeatApproxIdentity.tendsto_at μ p hn hmass htail
      f f.continuous.aestronglyMeasurable ‖f‖
      (fun y => by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm y)
      x f.continuous.continuousAt).const_mul (f x)

include hp hn hmass hsym hu
/-- The actual original L² pairing converges on every integrable bounded continuous L² test. -/
theorem inner_tendsto
    (htail : ∀ R > 0, ∀ x, Tendsto (fun t => HeatTailDilation.tail p μ t x R) (𝓝[>] 0) (𝓝 0))
    (f : BoundedContinuousFunction X ℝ) (hfi : Integrable (f : X → ℝ) μ)
    (hfm : MemLp (f : X → ℝ) 2 μ) :
    Tendsto (fun t => inner ℝ (hfm.toLp f)
      (HeatL2Decay.evolution μ p hp hn hmass hsym r C hu t (hfm.toLp f)))
      (𝓝[>] 0) (𝓝 (‖hfm.toLp f‖ ^ 2)) := by
  have hnorm : (∫ x, f x * f x ∂μ) = ‖hfm.toLp f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [hfm.coeFn_toLp] with x hx
    rw [hx]
  rw [← hnorm]
  apply (integral_pair_tendsto μ p hp hn hmass htail f hfi).congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [HeatL2Decay.evolution_of_pos μ p hp hn hmass hsym r C hu ht,
    PAM.L2Pairing.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [hfm.coeFn_toLp, HeatL2Operator.atTime_ae μ p hp hn hmass hsym r C hu t ht (hfm.toLp f)] with x hx htx
  rw [hx, htx]
  congr 1
  apply integral_congr_ae
  filter_upwards [hfm.coeFn_toLp] with y hy
  rw [hy]

/-- Actual contraction converts genuine pairing convergence into strong convergence on the test. -/
theorem tendsto_bounded_integrable
    (htail : ∀ R > 0, ∀ x, Tendsto (fun t => HeatTailDilation.tail p μ t x R) (𝓝[>] 0) (𝓝 0))
    (f : BoundedContinuousFunction X ℝ) (hfi : Integrable (f : X → ℝ) μ)
    (hfm : MemLp (f : X → ℝ) 2 μ) :
    Tendsto (fun t => HeatL2Decay.evolution μ p hp hn hmass hsym r C hu t (hfm.toLp f))
      (𝓝[>] 0) (𝓝 (hfm.toLp f)) := by
  let u := hfm.toLp f
  let T := HeatL2Decay.evolution μ p hp hn hmass hsym r C hu
  have hb : ∀ t, ‖T t u - u‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 - inner ℝ u (T t u)) := by
    intro t
    rw [norm_sub_sq_real, real_inner_comm (T t u) u]
    have hc := HeatL2Decay.norm_evolution_le μ p hp hn hmass hsym r C hu t u
    change ‖T t u‖ ≤ ‖u‖ at hc
    nlinarith [norm_nonneg (T t u), norm_nonneg u]
  have hlim := ((tendsto_const_nhds (x := ‖u‖ ^ 2)).sub (inner_tendsto μ p hp hn hmass hsym r C hu htail f hfi hfm)).const_mul 2
  simp only [u, sub_self, mul_zero] at hlim
  have hsq : Tendsto (fun t => ‖T t u - u‖ ^ 2) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun t => sq_nonneg _) (Eventually.of_forall hb) hlim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using hsqrt

omit [MetricSpace X] [BorelSpace X] in
/-- The actual identity extension at nonpositive times turns the right C0 limit into a full limit at zero. -/
theorem tendsto_nhds_zero_of_right (u : Lp ℝ 2 μ)
    (hright : Tendsto (fun t => HeatL2Decay.evolution μ p hp hn hmass hsym r C hu t u)
      (𝓝[>] 0) (𝓝 u)) :
    Tendsto (fun t => HeatL2Decay.evolution μ p hp hn hmass hsym r C hu t u) (𝓝 0) (𝓝 u) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh := Metric.tendsto_nhds.mp hright ε hε
  rw [eventually_nhdsWithin_iff] at hh
  filter_upwards [hh] with t ht
  by_cases hpos : 0 < t
  · exact ht hpos
  · simp only [HeatL2Decay.evolution, dite_eq_right hpos, ContinuousLinearMap.id_apply, dist_self]
    exact hε

variable (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
  Integrable (fun z => p s x z * p t z y) μ ∧
    (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
include hCK
omit [MetricSpace X] [BorelSpace X] in
/-- Actual CK and contraction compare two nonnegative times by their genuine increment. -/
theorem norm_sub_le_of_le (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (u : Lp ℝ 2 μ) :
    ‖HeatL2Decay.evolution μ p hp hn hmass hsym r C hu t u -
      HeatL2Decay.evolution μ p hp hn hmass hsym r C hu s u‖ ≤
    ‖HeatL2Decay.evolution μ p hp hn hmass hsym r C hu (t - s) u - u‖ := by
  let T := HeatL2Decay.evolution μ p hp hn hmass hsym r C hu
  have he := congrArg (fun L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ => L u)
    (HeatL2Decay.evolution_comp μ p hp hn hmass hsym r C hu hCK s (t - s) hs (sub_nonneg.mpr hst))
  have he' : T s (T (t - s) u) = T t u := by
    simpa only [ContinuousLinearMap.comp_apply, add_sub_cancel] using he
  calc
    _ = ‖T s (T (t - s) u - u)‖ := by rw [map_sub, he']
    _ ≤ _ := HeatL2Decay.norm_evolution_le μ p hp hn hmass hsym r C hu s _

omit [MetricSpace X] [BorelSpace X] in
/-- Original zero-C0 and actual CK imply continuous original L² orbits at every nonnegative time. -/
theorem continuous_orbit
    (hzero : ∀ u : Lp ℝ 2 μ, Tendsto
      (fun t => HeatL2Decay.evolution μ p hp hn hmass hsym r C hu t u) (𝓝 0) (𝓝 u))
    (u : Lp ℝ 2 μ) :
    Continuous (fun t : ℝ≥0 => HeatL2Decay.evolution μ p hp hn hmass hsym r C hu t u) := by
  let T := HeatL2Decay.evolution μ p hp hn hmass hsym r C hu
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have harg : Tendsto (fun s : ℝ≥0 => |(s : ℝ) - (t : ℝ)|) (𝓝 t) (𝓝 0) := by
    have hh : Continuous (fun s : ℝ≥0 => |(s : ℝ) - (t : ℝ)|) :=
      (NNReal.continuous_coe.sub continuous_const).abs
    simpa only [sub_self, abs_zero] using hh.tendsto t
  have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp ((hzero u).comp harg)
  apply squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) _ hnorm
  apply Eventually.of_forall
  intro s
  by_cases hst : (t : ℝ) ≤ (s : ℝ)
  · simpa only [Function.comp_def, abs_of_nonneg (sub_nonneg.mpr hst)] using
      norm_sub_le_of_le μ p hp hn hmass hsym r C hu hCK t s t.property hst u
  · have hst' : (s : ℝ) ≤ (t : ℝ) := le_of_not_ge hst
    have hh := norm_sub_le_of_le μ p hp hn hmass hsym r C hu hCK s t s.property hst' u
    simpa only [Function.comp_def, abs_of_nonpos (sub_nonpos.mpr hst'), neg_sub, norm_sub_rev] using hh

omit hCK
omit hp hn hmass hsym hu
/-- The actual integrable bounded continuous original L² test class. -/
def tests : Set (Lp ℝ 2 μ) :=
  {u | ∃ f : BoundedContinuousFunction X ℝ, Integrable (f : X → ℝ) μ ∧
    ∃ hf : MemLp (f : X → ℝ) 2 μ, hf.toLp f = u}

omit [SFinite μ] in
/-- Genuine compact-support approximation gives density of the integrable bounded continuous tests. -/
theorem dense_tests [LocallyCompactSpace X] [μ.Regular] :
    Dense (tests μ) := by
  intro u
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedEBall).2 fun ε hε => ?_
  obtain ⟨g, hgc, hgerr, hgcont, hgm⟩ :=
    (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hε.ne'
  let gc : C_c(X, ℝ) := ⟨⟨g, hgcont⟩, hgc⟩
  let gb := gc.toBoundedContinuousFunction
  refine ⟨hgm.toLp g, ⟨gb, hgcont.integrable_of_hasCompactSupport hgc, hgm, rfl⟩, ?_⟩
  rwa [Metric.mem_closedEBall', ← Lp.toLp_coeFn u (Lp.memLp u), Lp.edist_toLp_toLp]

include hp hn hmass hsym hu
/-- Actual dense-test convergence and actual heat contraction extend C0 to every original L² vector. -/
theorem tendsto_of_regular [LocallyCompactSpace X] [μ.Regular]
    (htail : ∀ R > 0, ∀ x, Tendsto (fun t => HeatTailDilation.tail p μ t x R) (𝓝[>] 0) (𝓝 0))
    (u : Lp ℝ 2 μ) :
    Tendsto (fun t => HeatL2Decay.evolution μ p hp hn hmass hsym r C hu t u) (𝓝[>] 0) (𝓝 u) := by
  let T := HeatL2Decay.evolution μ p hp hn hmass hsym r C hu
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨v, hv, huv⟩ := Metric.mem_closure_iff.mp (dense_tests μ u) (ε / 3) (by positivity)
  obtain ⟨f, hfi, hfm, rfl⟩ := hv
  have hsmall := Metric.tendsto_nhds.mp
    (tendsto_bounded_integrable μ p hp hn hmass hsym r C hu htail f hfi hfm)
    (ε / 3) (by positivity)
  filter_upwards [hsmall] with t ht
  rw [dist_eq_norm]
  have huv' : ‖u - hfm.toLp f‖ < ε / 3 := by simpa [dist_eq_norm] using huv
  have hvu : ‖hfm.toLp f - u‖ < ε / 3 := by rwa [norm_sub_rev]
  have ht' : ‖T t (hfm.toLp f) - hfm.toLp f‖ < ε / 3 := by simpa [dist_eq_norm] using ht
  have heq : T t u - u = T t (u - hfm.toLp f) +
      (T t (hfm.toLp f) - hfm.toLp f) + (hfm.toLp f - u) := by
    rw [map_sub]
    abel
  change ‖T t u - u‖ < ε
  rw [heq]
  have hc := HeatL2Decay.norm_evolution_le μ p hp hn hmass hsym r C hu t (u - hfm.toLp f)
  exact (norm_add_le _ _).trans_lt (by
    have hh := norm_add_le (T t (u - hfm.toLp f)) (T t (hfm.toLp f) - hfm.toLp f)
    change ‖T t (u - hfm.toLp f)‖ ≤ ‖u - hfm.toLp f‖ at hc
    linarith)

omit hp hn hmass hsym hu [SFinite μ] [BorelSpace X] in
/-- The original finite upper ball estimate yields local finiteness, without extra Radon assumptions. -/
theorem locallyFinite_of_upper (dh A : ℝ)
    (hball : ∀ x : X, ∀ R > 0, μ (Metric.ball x R) ≤ ENNReal.ofReal (A * R ^ dh)) :
    IsLocallyFiniteMeasure μ := by
  exact ⟨fun x => ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos,
    AhlforsMeasure.measure_ball_lt_top dh A hball x 1 one_pos⟩⟩

end BCCK.HeatL2C0

namespace BCCK.HeatL2C0

/-- The source Ahlfors/Borel/local-compact geometry and literal sub-Gaussian heat data give C0
on every original L² vector. All density/regularity/finite-measure requirements are derived. -/
theorem tendsto_of_ahlfors {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [LocallyCompactSpace X] (μ : Measure X) (p : ℝ → X → X → ℝ)
    (hp : Measurable (fun q : ℝ × (X × X) => p q.1 q.2.1 q.2.2))
    (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
    (hsym : ∀ t x y, p t x y = p t y x)
    (o : X) (dh dw a A c C : ℝ) (ha : 0 < a) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
    (hballLower : ∀ x : X, ∀ R > 0, ENNReal.ofReal (a * R ^ dh) ≤ μ (Metric.ball x R))
    (hballUpper : ∀ x : X, ∀ R > 0, μ (Metric.ball x R) ≤ ENNReal.ofReal (A * R ^ dh))
    (hlower : ∀ t > 0, ∀ x y,
      c * t ^ (-(dh / dw)) * Real.exp (-(C * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y)
    (hupper : ∀ t > 0, ∀ x y,
      p t x y ≤ C * t ^ (-(dh / dw)) * Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1))))) :
    let _ : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh A hballUpper
    let hn := HeatTailDilation.heat_nonneg p (dh / dw) dw c C hc hlower
    let hu := SubGaussianKernelBounds.uniform_upper p (dh / dw) dw c C hc.le hC.le hupper
    ∀ u : Lp ℝ 2 μ,
      Tendsto (fun t => HeatL2Decay.evolution μ p hp hn hmass hsym (dh / dw) C hu t u)
        (𝓝 0) (𝓝 u) := by
  let _ : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh A hballUpper
  let hn := HeatTailDilation.heat_nonneg p (dh / dw) dw c C hc hlower
  let hu := SubGaussianKernelBounds.uniform_upper p (dh / dw) dw c C hc.le hC.le hupper
  have : SecondCountableTopology X :=
    AhlforsSeparability.secondCountable_of_ahlfors o dh a A ha hballLower hballUpper
  have : IsLocallyFiniteMeasure μ := locallyFinite_of_upper μ dh A hballUpper
  have : SigmaCompactSpace X := inferInstance
  have : μ.Regular := inferInstance
  dsimp only
  intro u
  apply tendsto_nhds_zero_of_right μ p hp hn hmass hsym (dh / dw) C hu u
  exact tendsto_of_regular μ p hp hn hmass hsym (dh / dw) C hu
    (fun R hR x => HeatTailDilation.tail_tendsto_zero p (dh / dw) dw c C hdw hc hC hlower hupper μ hmass R hR x) u

/-- The full source data give genuinely continuous original L² heat orbits on all nonnegative times. -/
theorem continuous_orbit_of_ahlfors {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [LocallyCompactSpace X] (μ : Measure X) (p : ℝ → X → X → ℝ)
    (hp : Measurable (fun q : ℝ × (X × X) => p q.1 q.2.1 q.2.2))
    (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
    (hsym : ∀ t x y, p t x y = p t y x)
    (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
      Integrable (fun z => p s x z * p t z y) μ ∧
        (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
    (o : X) (dh dw a A c C : ℝ) (ha : 0 < a) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
    (hballLower : ∀ x : X, ∀ R > 0, ENNReal.ofReal (a * R ^ dh) ≤ μ (Metric.ball x R))
    (hballUpper : ∀ x : X, ∀ R > 0, μ (Metric.ball x R) ≤ ENNReal.ofReal (A * R ^ dh))
    (hlower : ∀ t > 0, ∀ x y,
      c * t ^ (-(dh / dw)) * Real.exp (-(C * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y)
    (hupper : ∀ t > 0, ∀ x y,
      p t x y ≤ C * t ^ (-(dh / dw)) * Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1))))) :
    let _ : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh A hballUpper
    let hn := HeatTailDilation.heat_nonneg p (dh / dw) dw c C hc hlower
    let hu := SubGaussianKernelBounds.uniform_upper p (dh / dw) dw c C hc.le hC.le hupper
    ∀ u : Lp ℝ 2 μ,
      Continuous (fun t : ℝ≥0 => HeatL2Decay.evolution μ p hp hn hmass hsym (dh / dw) C hu t u) := by
  let _ : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh A hballUpper
  let hn := HeatTailDilation.heat_nonneg p (dh / dw) dw c C hc hlower
  let hu := SubGaussianKernelBounds.uniform_upper p (dh / dw) dw c C hc.le hC.le hupper
  dsimp only
  intro u
  exact continuous_orbit μ p hp hn hmass hsym (dh / dw) C hu hCK
    (tendsto_of_ahlfors μ p hp hmass hsym o dh dw a A c C ha hdw hc hC
      hballLower hballUpper hlower hupper) u

end BCCK.HeatL2C0
