module
public import BCCK.SourceBallKilledMassDefect
public import BCCK.HeatTailDilation
/-!
# Genuine original small-time ball-exit upper bound

The proved interior Hunt mass defect and original one-time heat tail imply an
exponential bound on the actual completed first-exit event, including exits at
the horizon. Ahlfors upper volume cancels the inverse heat dimension power.
Constants precede all starting points, centers, radii and positive times.
Neither an exit bound nor a killed-kernel regularity conclusion is supplied.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.SourceBallExitUpper
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [mΩ : MeasurableSpace Ω]
  (μ : Measure X) (p : ℝ → X → X → ℝ) (P : X → Measure Ω)
  [∀ x, IsProbabilityMeasure (P x)] (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X)
  (hadapt : Adapted ℱ B) (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (hc : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun s : ℝ≥0 ↦ B s ω))
  (r dw c C : ℝ) (hdw : 1 < dw) (hcv : 0 < c) (hCv : 0 < C)
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (hlower : ∀ s > 0, ∀ x y,
    c * s ^ (-r) * Real.exp (-(C * (dist x y ^ dw / s) ^ (1 / (dw - 1)))) ≤ p s x y)
  (hupper : ∀ s > 0, ∀ x y,
    p s x y ≤ C * s ^ (-r) * Real.exp (-(c * (dist x y ^ dw / s) ^ (1 / (dw - 1)))))

variable [SecondCountableTopology X] [SFinite μ]
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})

include hdw hcv hCv hlaw hlower hupper in
omit [SecondCountableTopology X] [SFinite μ] in
/-- The original positive heat row has the already derived exponential tail. -/
theorem tail_bound (t : ℝ≥0) (ht : 0 < t) (x : X) (a : ℝ) (ha : 0 < a) :
    HeatL2Operator.rowMeasure μ (p t) x (Metric.ball x a)ᶜ ≤
      ENNReal.ofReal (HeatTailDilation.prefactor r (1 / (dw-1)) c C *
        Real.exp (-((c / 2) * (a ^ dw / t) ^ (1 / (dw-1))))) := by
  have hm : ∀ s > 0, ∀ y, ∫ v, p s y v ∂μ = 1 := by
    intro s hs y
    exact HeatTransitionExpectation.row_mass μ (P y) (B s.toNNReal) (p s) y
      (by simpa only [Real.coe_toNNReal s hs.le] using
        (hlaw s.toNNReal (Real.toNNReal_pos.mpr hs) y))
  have hi := HeatL2Operator.integrable_kernel_row μ (p t) (hm t ht) x
  have hn : ∀ v, 0 ≤ p t x v := by
    intro v
    exact (mul_nonneg (mul_nonneg hcv.le (Real.rpow_nonneg ht.le _))
      (Real.exp_pos _).le).trans (hlower t ht x v)
  rw [HeatL2Operator.rowMeasure,withDensity_apply _ measurableSet_ball.compl,
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (Eventually.of_forall hn)]
  exact ENNReal.ofReal_le_ofReal
    (HeatTailDilation.tail_le p r dw c C hdw hcv hCv hlower hupper μ hm a t ha ht x)
include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp in
/-- A single structural coefficient controls lost killed mass on every interior margin. -/
theorem uniform_lost_mass (CV : ℝ) (hCV : 0 < CV)
    (hvol : ∀ x : X, ∀ a > 0,
      μ (Metric.ball x a) ≤ ENNReal.ofReal (CV * a ^ (dw*r))) :
    ∃ L : ℝ, 0 < L ∧ ∀ (x z : X) (R a : ℝ) (t : ℝ≥0), 0 < a → 0 < t →
      dist x z + 2*a ≤ R → (t : ℝ) ≤ a ^ dw →
      1 - BallKilledLaw.law (P x) B z R t univ ≤ ENNReal.ofReal
        (L * Real.exp (-(c / 2) * (a ^ dw / t) ^ (1 / (dw-1)))) := by
  obtain ⟨K,hK,hbound⟩ := SourceBallKilledMassDefect.small_time_bound μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper hp
  let P0 := HeatTailDilation.prefactor r (1 / (dw-1)) c C
  have hP : 0 < P0 := HeatTailDilation.prefactor_pos r hcv hCv
  refine ⟨P0+K*CV,add_pos hP (mul_pos hK hCV),?_⟩
  intro x z R a t ha ht hmargin htime
  have hx : dist x z < R := by linarith
  have hgap : ∀ v ∈ Metric.ball x a, a ≤ R-dist v z := by
    intro v hv
    have hvx : dist v x < a := hv
    have hh := dist_triangle v x z
    linarith
  have hb := hbound x z R t ht a ha (Metric.ball x a) measurableSet_ball hx hgap htime
  let e := Real.exp (-(c / 2) * (a ^ dw / t) ^ (1 / (dw-1)))
  let M := K * a ^ (-(dw*r)) * e
  have he : 0 < e := Real.exp_pos _
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hK.le (Real.rpow_nonneg ha.le _)) he.le
  have ht0 := tail_bound μ p P B r dw c C hdw hcv hCv hlaw hlower hupper t ht x a ha
  have ht1 : HeatL2Operator.rowMeasure μ (p t) x (Metric.ball x a)ᶜ ≤
      ENNReal.ofReal (P0*e) := by
    simpa only [P0,e,neg_mul] using ht0
  have hcancel : a ^ (-(dw*r)) * a ^ (dw*r) = 1 := by
    rw [Real.rpow_neg ha.le]
    exact inv_mul_cancel₀ (Real.rpow_pos_of_pos ha _).ne'
  have hprod : M * (CV*a^(dw*r)) = K*CV*e := by
    calc
      _ = K*CV*e*(a ^ (-(dw*r)) * a ^ (dw*r)) := by dsimp [M]; ring
      _ = _ := by rw [hcancel,mul_one]
  calc
    _ ≤ HeatL2Operator.rowMeasure μ (p t) x (Metric.ball x a)ᶜ +
        ENNReal.ofReal M * μ (Metric.ball x a) := hb
    _ ≤ ENNReal.ofReal (P0*e) + ENNReal.ofReal M * ENNReal.ofReal (CV*a^(dw*r)) :=
      add_le_add ht1 (mul_le_mul' le_rfl (hvol x a ha))
    _ = ENNReal.ofReal ((P0+K*CV)*e) := by
      rw [← ENNReal.ofReal_mul hM,hprod,← ENNReal.ofReal_add (mul_pos hP he).le
        (mul_nonneg (mul_pos hK hCV).le he.le)]
      congr 1
      ring
include hadapt hc in
omit [SecondCountableTopology X] [SFinite μ] in
/-- The true completed exit event, including equality at the horizon, is exactly the mass defect. -/
theorem exit_probability_eq_defect (x z : X) (R : ℝ) (t : ℝ≥0) :
    (P x).completion {ω | ContinuousBallExitTime.firstHit B z R
      (PAM.ProbabilityCompletion.forget (P x) ω) ≤ (t : WithTop ℝ≥0)} =
      1 - BallKilledLaw.law (P x) B z R t univ := by
  rw [BallKilledLaw.mass (P x) ℱ B hadapt z R t]
  have hh := measure_compl (BallKilledLaw.measurable_survives (P x) ℱ B hadapt z R t (hc x))
    (measure_ne_top (P x).completion (BallKilledLaw.survives (P x) B z R t))
  simpa only [BallKilledLaw.survives,compl_ofPred,not_lt,measure_univ] using hh

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp in
/-- The same original process obeys a uniform exponential small-time exit bound. -/
theorem uniform_exit_probability (CV : ℝ) (hCV : 0 < CV)
    (hvol : ∀ x : X, ∀ a > 0,
      μ (Metric.ball x a) ≤ ENNReal.ofReal (CV * a ^ (dw*r))) :
    ∃ L : ℝ, 0 < L ∧ ∀ (x z : X) (R a : ℝ) (t : ℝ≥0), 0 < a → 0 < t →
      dist x z + 2*a ≤ R → (t : ℝ) ≤ a ^ dw →
      (P x).completion {ω | ContinuousBallExitTime.firstHit B z R
        (PAM.ProbabilityCompletion.forget (P x) ω) ≤ (t : WithTop ℝ≥0)} ≤ ENNReal.ofReal
        (L * Real.exp (-(c / 2) * (a ^ dw / t) ^ (1 / (dw-1)))) := by
  obtain ⟨L,hL,hbound⟩ := uniform_lost_mass μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp CV hCV hvol
  refine ⟨L,hL,?_⟩
  intro x z R a t ha ht hmargin htime
  rw [exit_probability_eq_defect P ℱ B hadapt hc x z R t]
  exact hbound x z R a t ha ht hmargin htime
include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp in
/-- Literal source Ahlfors scaling yields the actual uniform exit probability bound. -/
theorem ahlfors_exit_probability (dh CV : ℝ) (hCV : 0 < CV) (hratio : r = dh / dw)
    (hvol : ∀ x : X, ∀ a > 0,
      μ (Metric.ball x a) ≤ ENNReal.ofReal (CV * a ^ dh)) :
    ∃ L : ℝ, 0 < L ∧ ∀ (x z : X) (R a : ℝ) (t : ℝ≥0), 0 < a → 0 < t →
      dist x z + 2*a ≤ R → (t : ℝ) ≤ a ^ dw →
      (P x).completion {ω | ContinuousBallExitTime.firstHit B z R
        (PAM.ProbabilityCompletion.forget (P x) ω) ≤ (t : WithTop ℝ≥0)} ≤ ENNReal.ofReal
        (L * Real.exp (-(c / 2) * (a ^ dw / t) ^ (1 / (dw-1)))) := by
  have hexp : dw*r = dh := by rw [hratio]; field_simp
  exact uniform_exit_probability μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp CV hCV (by simpa only [hexp] using hvol)
end BCCK.SourceBallExitUpper
