module

public import BCCK.PositiveExitTime
public import BCCK.SourceBallExitLower

/-! # Exact source exit objects, shared witnesses and intermediate assertion binders

This adapter uses the literal source dh>0,dw≥2 and p exponent -dh/dw. Positivity,
the dimension ratio and the positive-time exit identification are DERIVED. One
SAME pair epsilon,delta witnesses the raw original-law one-step, n-step and
all-time exit estimates. These are actual source-process statements; no
Dirichlet/Hunt existence or canonical BGK killed-kernel attribution is asserted.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.SourceExitAtoms

/-- The exact positive structural exponential rate in the source proof. -/
def rate (a b dw : ℝ) : ℝ := a ^ (-dw) * Real.log (1 / b)

/-- The source geometric witnesses give a genuinely positive rate. -/
theorem rate_pos (a b dw : ℝ) (ha : 0 < a) (hb : 0 < b) (hb1 : b < 1) :
    0 < rate a b dw := by
  have hl : 0 < Real.log (1 / b) := by
    rw [one_div, Real.log_inv]
    exact neg_pos.mpr (Real.log_neg hb hb1)
  exact mul_pos (Real.rpow_pos_of_pos ha _) hl

/-- Literal source ceiling comparison, for every nonnegative real time. -/
theorem ceil_bound (a R dw t : ℝ) (ha : 0 < a) (hR : 0 < R) (ht : 0 ≤ t) :
    (Nat.ceil (t / (a * R) ^ dw) : ℝ) ≤ t / (a * R) ^ dw + 1 :=
  (Nat.ceil_lt_add_one (div_nonneg ht (Real.rpow_pos_of_pos (mul_pos ha hR) _).le)).le

/-- The source ceiling covers original time, with exact nonnegative-time embedding. -/
theorem time_le_ceiling (a R dw t : ℝ) (ha : 0 < a) (hR : 0 < R) (ht : 0 ≤ t) :
    Real.toNNReal t ≤ Nat.ceil (t / (a * R) ^ dw) • Real.toNNReal ((a * R) ^ dw) := by
  have hp : 0 < (a * R) ^ dw := Real.rpow_pos_of_pos (mul_pos ha hR) _
  have he : (Real.toNNReal t : ℝ) ≤
      (Nat.ceil (t / (a * R) ^ dw) : ℝ) * (Real.toNNReal ((a * R) ^ dw) : ℝ) := by
    rw [Real.coe_toNNReal t ht, Real.coe_toNNReal _ hp.le]
    exact (div_le_iff₀ hp).mp (Nat.le_ceil _)
  rw [nsmul_eq_mul]
  exact_mod_cast he

/-- Exact scalar geometric estimate with ALL source scaling and logarithmic factors. -/
theorem scaled_geometric (a b R dw t : ℝ) (ha : 0 < a) (hb : 0 < b) (hb1 : b < 1)
    (hR : 0 < R) (ht : 0 ≤ t) :
    b * Real.exp (-rate a b dw * t / R ^ dw) ≤ b ^ Nat.ceil (t / (a * R) ^ dw) := by
  have he : -rate a b dw * t / R ^ dw = Real.log b * (t / (a * R) ^ dw) := by
    rw [rate, one_div, Real.log_inv, Real.mul_rpow ha.le hR.le, Real.rpow_neg ha.le]
    field_simp
  rw [he]
  exact SourceBallExitLower.geometric_ceil b _ hb hb1
    (div_nonneg ht (Real.rpow_pos_of_pos (mul_pos ha hR) _).le)

variable {X Ω : Type*} [MetricSpace X]

/-- ACTUAL positive-exit survival to the source ceiling implies survival to the original time. -/
theorem survival_subset (B : ℝ≥0 → Ω → X) (z : X) (R a dw t : ℝ)
    (ha : 0 < a) (hR : 0 < R) (ht : 0 ≤ t) :
    {ω | (Nat.ceil (t / (a * R) ^ dw) • Real.toNNReal ((a * R) ^ dw) : WithTop ℝ≥0) <
      PositiveExitTime.exit B z R ω} ⊆
      {ω | (Real.toNNReal t : WithTop ℝ≥0) < PositiveExitTime.exit B z R ω} := by
  intro ω hω
  exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr (time_le_ceiling a R dw t ha hR ht)) hω

variable [MeasurableSpace X] [BorelSpace X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) (p : ℝ → X → X → ℝ) (P : X → Measure Ω)
  [∀ x, IsProbabilityMeasure (P x)] (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X)
  (hadapt : Adapted ℱ B) (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (hc : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun s : ℝ≥0 ↦ B s ω))
  (dh dw : ℝ) (hdh : 0 < dh) (hdw : 2 ≤ dw)
  (cV CV : ℝ) (hcV : 0 < cV)
  (hvolL : ∀ z : X, ∀ s > 0, ENNReal.ofReal (cV * s ^ dh) ≤ μ (Metric.ball z s))
  (hvolU : ∀ z : X, ∀ s > 0, μ (Metric.ball z s) ≤ ENNReal.ofReal (CV * s ^ dh))
  (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
  (cH CH : ℝ) (hcH : 0 < cH) (hCH : 0 < CH)
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (hlower : ∀ s > 0, ∀ x y, cH * s ^ (-dh / dw) *
    Real.exp (-(CH * (dist x y ^ dw / s) ^ (1 / (dw - 1)))) ≤ p s x y)
  (hupper : ∀ s > 0, ∀ x y, p s x y ≤ CH * s ^ (-dh / dw) *
    Real.exp (-(cH * (dist x y ^ dw / s) ^ (1 / (dw - 1)))))

include hadapt hsmp hc hdh hdw hcV hvolL hvolU hp hcH hCH hlaw hlower hupper in
/-- One SAME source pair witnesses exact positive-time one-step, n-step and all-time exit bounds. -/
theorem source_all :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ ∀ (z : X) (R : ℝ), 0 < R →
      (∀ y, dist y z < a ^ 2 * R → b ≤ (P y).real
        {ω | (Real.toNNReal ((a * R) ^ dw) : WithTop ℝ≥0) < PositiveExitTime.exit B z R ω ∧
          B (Real.toNNReal ((a * R) ^ dw)) ω ∈ Metric.ball z (a ^ 2 * R)}) ∧
      (∀ n : ℕ, 1 ≤ n → b ^ n ≤ (P z).real
        {ω | (n • Real.toNNReal ((a * R) ^ dw) : WithTop ℝ≥0) < PositiveExitTime.exit B z R ω ∧
          B (n • Real.toNNReal ((a * R) ^ dw)) ω ∈ Metric.ball z (a ^ 2 * R)}) ∧
      (∀ t : ℝ, 0 < t → b * Real.exp (-rate a b dw * t / R ^ dw) ≤
        (P z).real {ω | (Real.toNNReal t : WithTop ℝ≥0) < PositiveExitTime.exit B z R ω}) := by
  have hdw0 : 0 < dw := lt_of_lt_of_le zero_lt_two hdw
  have hdw1 : 1 < dw := lt_of_lt_of_le one_lt_two hdw
  have hr : 0 ≤ dh / dw := div_nonneg hdh.le hdw0.le
  have hdim : dw * (dh / dw) = dh := by field_simp
  have hl : ∀ s > 0, ∀ x y, cH * s ^ (-(dh / dw)) *
      Real.exp (-(CH * (dist x y ^ dw / s) ^ (1 / (dw - 1)))) ≤ p s x y := by
    intro s hs x y
    simpa only [neg_div] using hlower s hs x y
  have hu : ∀ s > 0, ∀ x y, p s x y ≤ CH * s ^ (-(dh / dw)) *
      Real.exp (-(cH * (dist x y ^ dw / s) ^ (1 / (dw - 1)))) := by
    intro s hs x y
    simpa only [neg_div] using hupper s hs x y
  have hn : ∀ s > 0, ∀ x y, 0 ≤ p s x y := by
    intro s hs x y
    exact (mul_nonneg (mul_nonneg hcH.le (Real.rpow_nonneg hs.le _))
      (Real.exp_pos _).le).trans (hl s hs x y)
  by_cases hX : Nonempty X
  · obtain ⟨o⟩ := hX
    have : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh CV hvolU
    have : SecondCountableTopology X :=
      AhlforsSeparability.secondCountable_of_ahlfors o dh cV CV hcV hvolL hvolU
    obtain ⟨a, b, ha, ha1, hb, hb1, hstep⟩ := SourceBallSquaredCoreReturn.lower_bound
      μ p P ℱ B hadapt hsmp hc (dh / dw) dw cH CH hdw1 hcH hCH hlaw hl hu hp hn
      dh cV hcV hr hdim hvolL
    refine ⟨a, b, ha, ha1.trans_lt (by norm_num), hb, hb1, ?_⟩
    intro z R hR
    let h : ℝ≥0 := Real.toNNReal ((a * R) ^ dw)
    have hh : 0 < h := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (mul_pos ha hR) _)
    have hρR : a ^ 2 * R ≤ R := by
      have ha2 : a ^ 2 ≤ 1 := by nlinarith
      exact (mul_le_mul_of_nonneg_right ha2 hR.le).trans_eq (one_mul R)
    have hstart (y : X) (hy : dist y z < R) : ∀ᵐ ω ∂P y, dist (B 0 ω) z < R :=
      SourceBallExitInterior.starts_inside μ p P ℱ B hadapt hsmp hc (dh / dw) dw cH CH
        hdw1 hcH hCH hlaw hl hu y z R hy
    have hreturn : ∀ y, dist y z < a ^ 2 * R →
        b ≤ (BallKilledLaw.law (P y) B z R h).real (Metric.ball z (a ^ 2 * R)) := by
      intro y hy
      have he := hstep z R hR y hy
      have hfin : BallKilledLaw.law (P y) B z R h (Metric.ball z (a ^ 2 * R)) ≠ ∞ :=
        ne_top_of_le_ne_top (by simp) ((measure_mono (subset_univ _)).trans
          (BallKilledLaw.mass_le_one (P y) ℱ B hadapt z R h))
      simpa only [ENNReal.toReal_ofReal hb.le, measureReal_def] using ENNReal.toReal_mono hfin he
    have hexit (y : X) (hy : dist y z < R) :
        PositiveExitTime.exit B z R =ᵐ[P y] ContinuousBallExitTime.firstHit B z R :=
      PositiveExitTime.ae_eq_firstHit (P y) B z R (hstart y hy)
    have hsame (y : X) (hy : dist y z < R) (s : ℝ≥0) :
        {ω | (s : WithTop ℝ≥0) < PositiveExitTime.exit B z R ω ∧ B s ω ∈ Metric.ball z (a ^ 2 * R)}
          =ᵐ[P y] {ω | (s : WithTop ℝ≥0) < ContinuousBallExitTime.firstHit B z R ω ∧
            B s ω ∈ Metric.ball z (a ^ 2 * R)} := by
      filter_upwards [hexit y hy] with ω hω
      exact congrArg (fun q ↦ (s : WithTop ℝ≥0) < q ∧ B s ω ∈ Metric.ball z (a ^ 2 * R)) hω
    have hstartCore : ∀ᵐ ω ∂P z, dist (B 0 ω) z < a ^ 2 * R :=
      SourceBallExitInterior.starts_inside μ p P ℱ B hadapt hsmp hc (dh / dw) dw cH CH
        hdw1 hcH hCH hlaw hl hu z z (a ^ 2 * R) (by simp; positivity)
    have hnstep (n : ℕ) : b ^ n ≤ (P z).real
        {ω | (n • h : WithTop ℝ≥0) < PositiveExitTime.exit B z R ω ∧
          B (n • h) ω ∈ Metric.ball z (a ^ 2 * R)} := by
      have he := BallSurvivalIteration.iterate μ p P B
        (fun u ↦ (hadapt u).mono (ℱ.le u) le_rfl) hp hn hlaw ℱ hadapt hsmp
        z R (a ^ 2 * R) h hh hc b hb.le hreturn z hρR hstartCore n
      have hprob : (P z).completion.real
          (BallSurvivalEvents.event (P z) B z R (a ^ 2 * R) (n • h)) =
          (P z).real {ω | (n • h : WithTop ℝ≥0) < ContinuousBallExitTime.firstHit B z R ω ∧
            B (n • h) ω ∈ Metric.ball z (a ^ 2 * R)} := by
        rfl
      rw [hprob] at he
      exact he.trans_eq (measureReal_congr (hsame z (by simpa using hR) (n • h))).symm
    refine ⟨?_, fun n _ ↦ hnstep n, ?_⟩
    · intro y hy
      have he := hreturn y hy
      rw [PositiveExitTime.killed_real_eq (P y) ℱ B hadapt z R (a ^ 2 * R) h] at he
      exact he.trans_eq (measureReal_congr (hsame y (hy.trans_le hρR) h)).symm
    · intro t ht
      have hpw : 0 < (a * R) ^ dw := Real.rpow_pos_of_pos (mul_pos ha hR) _
      let n := Nat.ceil (t / (a * R) ^ dw)
      have hsub : {ω | (n • h : WithTop ℝ≥0) < PositiveExitTime.exit B z R ω ∧
          B (n • h) ω ∈ Metric.ball z (a ^ 2 * R)} ⊆
          {ω | (Real.toNNReal t : WithTop ℝ≥0) < PositiveExitTime.exit B z R ω} := by
        intro ω hω
        exact survival_subset B z R a dw t ha hR ht.le hω.1
      exact (scaled_geometric a b R dw t ha hb hb1 hR ht.le).trans
        ((hnstep n).trans (measureReal_mono hsub))
  · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    intro z
    exact False.elim (hX ⟨z⟩)

include hadapt hsmp hc hdh hdw hcV hvolL hvolU hp hcH hCH hlaw hlower hupper in
/-- Literal source eq:one-step infimum over the exact original squared core. -/
theorem one_step_inf :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ ∀ (z : X) (R : ℝ), 0 < R →
      b ≤ ⨅ y : {y : X // dist y z < a ^ 2 * R}, (P y).real
        {ω | (Real.toNNReal ((a * R) ^ dw) : WithTop ℝ≥0) < PositiveExitTime.exit B z R ω ∧
          B (Real.toNNReal ((a * R) ^ dw)) ω ∈ Metric.ball z (a ^ 2 * R)} := by
  obtain ⟨a, b, ha, ha1, hb, hb1, hbound⟩ := source_all
    μ p P ℱ B hadapt hsmp hc dh dw hdh hdw cV CV hcV hvolL hvolU hp cH CH hcH hCH hlaw hlower hupper
  refine ⟨a, b, ha, ha1, hb, hb1, ?_⟩
  intro z R hR
  have : Nonempty {y : X // dist y z < a ^ 2 * R} := ⟨⟨z, by simp; positivity⟩⟩
  exact le_ciInf (fun y ↦ (hbound z R hR).1 y y.property)

include hadapt hsmp hc hdh hdw hcV hvolL hvolU hp hcH hCH hlaw hlower hupper in
/-- Literal source integer-step survival AND return under the ORIGINAL center starting law. -/
theorem n_step_bound :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ ∀ (z : X) (R : ℝ), 0 < R →
      ∀ n : ℕ, 1 ≤ n → b ^ n ≤ (P z).real
        {ω | (n • Real.toNNReal ((a * R) ^ dw) : WithTop ℝ≥0) < PositiveExitTime.exit B z R ω ∧
          B (n • Real.toNNReal ((a * R) ^ dw)) ω ∈ Metric.ball z (a ^ 2 * R)} := by
  obtain ⟨a, b, ha, ha1, hb, hb1, hbound⟩ := source_all
    μ p P ℱ B hadapt hsmp hc dh dw hdh hdw cV CV hcV hvolL hvolU hp cH CH hcH hCH hlaw hlower hupper
  exact ⟨a, b, ha, ha1, hb, hb1, fun z R hR ↦ (hbound z R hR).2.1⟩

include hadapt hsmp hc hdh hdw hcV hvolL hvolU hp hcH hCH hlaw hlower hupper in
/-- Literal eq:exit-LB with positive-time infimum exit, exact dh/dw and NO target premise. -/
theorem exit_bound :
    ∃ δ Cexit : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < Cexit ∧ ∀ (z : X) (R : ℝ), 0 < R →
      ∀ t : ℝ, 0 < t → δ * Real.exp (-Cexit * t / R ^ dw) ≤
        (P z).real {ω | (Real.toNNReal t : WithTop ℝ≥0) < PositiveExitTime.exit B z R ω} := by
  obtain ⟨a, b, ha, _ha1, hb, hb1, hbound⟩ := source_all
    μ p P ℱ B hadapt hsmp hc dh dw hdh hdw cV CV hcV hvolL hvolU hp cH CH hcH hCH hlaw hlower hupper
  exact ⟨b, rate a b dw, hb, hb1, rate_pos a b dw ha hb hb1,
    fun z R hR ↦ (hbound z R hR).2.2⟩

end BCCK.SourceExitAtoms
