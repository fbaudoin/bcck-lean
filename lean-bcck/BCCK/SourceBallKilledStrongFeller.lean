module
public import BCCK.SourceBallKilledHeatApproximation
public import BCCK.SourceBallExitUpper
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
/-!
# Genuine strong Feller property of the original killed process inside its ball

Actual short-time original heat averages converge locally uniformly to each
positive-time killed average. Their genuine error is controlled by the derived
original exit probability, which tends to zero uniformly at a fixed interior
margin. The uniform limit theorem gives continuity for every bounded Borel
observable. No killed continuity, symmetry or form association is assumed.
-/
@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.SourceBallKilledStrongFeller
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) (p : ℝ → X → X → ℝ)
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

variable [SFinite μ] (CV : ℝ) (hCV : 0 < CV)
  (hvol : ∀ x : X, ∀ a > 0, μ (Metric.ball x a) ≤ ENNReal.ofReal (CV*a^(dw*r)))
local notation "κ" => SourceBallKilledSemigroup.kernel μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp
local notation "V" => SourceBallKilledAverage.value μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp
local notation "A" => SourceBallKilledHeatApproximation.approximation μ p P ℱ B hadapt hsmp hc
  r dw c C hdw hcv hCv hlaw hlower hupper hp

include hCV hvol in
/-- Actual short original heat steps converge uniformly on each fixed interior margin. -/
theorem tendstoUniformlyOn (z : X) (R : ℝ) (t : ℝ≥0) (ht : 0 < t)
    (f : X → ℝ) (hf : Measurable f) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M)
    (a : ℝ) (ha : 0 < a) (S : Set X) (hS : ∀ x ∈ S, dist x z+2*a ≤ R) :
    TendstoUniformlyOn (fun δ : ℝ ↦ A z R t δ.toNNReal f) (V z R t f) (𝓝[>] 0) S := by
  obtain ⟨L,hL,hbound⟩ := SourceBallExitUpper.uniform_lost_mass μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper hp CV hCV hvol
  have he : Tendsto (fun δ : ℝ ↦ M*(L*Real.exp (-(c/2)*(a^dw/δ)^(1/(dw-1)))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_assoc,neg_mul] using
      HeatTailDilation.envelope_tendsto_zero (M*L) c a dw hcv ha hdw
  have hδt : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < (t : ℝ) :=
    (eventually_lt_nhds (show (0 : ℝ) < (t : ℝ) from ht)).filter_mono nhdsWithin_le_nhds
  have hδa : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < a^dw :=
    (eventually_lt_nhds (Real.rpow_pos_of_pos ha dw)).filter_mono nhdsWithin_le_nhds
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hsmall := (tendsto_order.1 he).2 ε hε
  filter_upwards [hsmall,self_mem_nhdsWithin,hδt,hδa] with δ hsmall hδ hδt hδa
  intro x hx
  have hδ0 : 0 < δ := hδ
  have hδN : 0 < δ.toNNReal := Real.toNNReal_pos.mpr hδ0
  have hδNt : δ.toNNReal < t := by
    exact_mod_cast (show (δ.toNNReal : ℝ) < (t : ℝ) from
      (Real.coe_toNNReal δ hδ0.le).trans_lt hδt)
  have herr := SourceBallKilledHeatApproximation.norm_error_le μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper hp z R t δ.toNNReal hδN hδNt f hf M hM hb x
  have hdef := hbound x z R a δ.toNNReal ha hδN (hS x hx)
    (by simpa only [Real.coe_toNNReal δ hδ0.le] using hδa.le)
  change 1-κ z R δ.toNNReal x univ ≤ _ at hdef
  have hreal := ENNReal.toReal_le_of_le_ofReal
    (mul_pos hL (Real.exp_pos _)).le hdef
  rw [dist_comm,dist_eq_norm]
  apply (herr.trans (mul_le_mul_of_nonneg_left hreal hM)).trans_lt
  simpa only [Real.coe_toNNReal δ hδ0.le] using hsmall

include hCV hvol in
/-- The actual killed semigroup is strong Feller at every positive time inside the ball. -/
theorem continuousOn_value (z : X) (R : ℝ) (t : ℝ≥0) (ht : 0 < t)
    (f : X → ℝ) (hf : Measurable f) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M) :
    ContinuousOn (V z R t f) (Metric.ball z R) := by
  intro x hx
  have hgap : 0 < R-dist x z := sub_pos.mpr hx
  let a := (R-dist x z)/4
  have ha : 0 < a := div_pos hgap (by norm_num)
  have hmargin : ∀ y ∈ Metric.ball x a, dist y z+2*a ≤ R := by
    intro y hy
    have hyx : dist y x < a := hy
    have hh := dist_triangle y x z
    dsimp only [a] at *
    linarith
  have huni := tendstoUniformlyOn μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp CV hCV hvol z R t ht f hf M hM hb a ha (Metric.ball x a) hmargin
  have hcont : ContinuousOn (V z R t f) (Metric.ball x a) := by
    apply huni.continuousOn
    apply Filter.Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (SourceBallKilledHeatApproximation.continuous_approximation μ p P ℱ B hadapt hsmp hc
      r dw c C hdw hcv hCv hlaw hlower hupper hp z R t δ.toNNReal
      (Real.toNNReal_pos.mpr hδ) f hf M hM hb).continuousOn
  exact (hcont.continuousAt (Metric.ball_mem_nhds x ha)).continuousWithinAt
/-- The literal original Ahlfors dimension and heat exponent give killed strong Feller. -/
theorem ahlfors_continuousOn (dh Cvol : ℝ) (hCvol : 0 < Cvol) (hratio : r = dh/dw)
    (hVolume : ∀ x : X, ∀ a > 0,
      μ (Metric.ball x a) ≤ ENNReal.ofReal (Cvol*a^dh))
    (z : X) (R : ℝ) (t : ℝ≥0) (ht : 0 < t)
    (f : X → ℝ) (hf : Measurable f) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M) :
    ContinuousOn (V z R t f) (Metric.ball z R) := by
  have hexp : dw*r=dh := by rw [hratio]; field_simp
  exact continuousOn_value μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp
    Cvol hCvol (by simpa only [hexp] using hVolume) z R t ht f hf M hM hb
end BCCK.SourceBallKilledStrongFeller
