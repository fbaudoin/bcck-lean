module
public import BCCK.SourceCylinderOscillation
public import BCCK.BackwardCylinder

/-! The actual original heat-profile oscillation contracts on genuine nested cylinders. -/
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.HeatProfileOscillation
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

omit [MetricSpace X] in
/-- Literal heat profiles remain within their original pointwise bounds at every real time;
nonpositive times use exactly the original initial representative. -/
theorem bounds (μ : Measure X) (p : ℝ → X → X → ℝ)
    (heat : SourceHeatKernelProperties.Properties μ p) (g : X → ℝ)
    (hgn : ∀ y, 0 ≤ g y) (L : ℝ) (hgb : ∀ y, ‖g y‖ ≤ L) :
    ∀ q : ℝ × X, 0 ≤ HeatInitialProfile.value μ p g q.1 q.2 ∧
      HeatInitialProfile.value μ p g q.1 q.2 ≤ L := by
  intro q
  by_cases ht : 0 < q.1
  · have hn := HeatBoundedProfileSemigroup.norm_le μ p heat g L hgb q.1 ht q.2
    rw [Real.norm_eq_abs] at hn
    exact ⟨HeatBoundedProfileSemigroup.nonneg μ p heat g hgn q.1 ht q.2,
      (le_abs_self _).trans hn⟩
  · have hn := hgb q.2
    rw [Real.norm_eq_abs] at hn
    simpa only [HeatInitialProfile.value, ite_eq_right ht] using
      And.intro (hgn q.2) ((le_abs_self _).trans hn)

end BCCK.HeatProfileOscillation

namespace BCCK.SourceHeatCylinderOscillation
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

variable (dh cV CV : ℝ) (hcV : 0 < cV)
  (hvolL : ∀ x : X, ∀ a > 0, ENNReal.ofReal (cV*a^dh) ≤ μ (Metric.ball x a))
  (hvolU : ∀ x : X, ∀ a > 0, μ (Metric.ball x a) ≤ ENNReal.ofReal (CV*a^dh))
local notation "hn" => SourceBallKilledSemigroup.nonneg p r dw c C hcv hlower
local notation "κ" => SourceBallKilledSemigroup.kernel μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp


local notation "F" => SourceBallHuntDensityMeasurable.kernel p P B
local notation "HD" => SourceBallHuntDensityMeasurable.density μ p P ℱ B hadapt hsmp hc
  r dw c C hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU
local notation "HN" => SourceBallHuntDensityMeasurable.nonneg μ p P ℱ B hadapt hsmp hc
  r dw c C hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU
local notation "HM" => SourceBallHuntDensityMeasurable.measurable_full μ p P ℱ B hadapt hsmp hc
  r dw c C hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU



include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hcV hvolL hvolU in
/-- Actual closed-cylinder oscillations contract with one structural radius and factor. -/
theorem contraction (hr : 0 ≤ r) (hdim : dw*r = dh) (hCV : 0 < CV)
    (heat : SourceHeatKernelProperties.Properties μ p) :
    ∃ δ ρ : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ t > 0, ∀ z : X, ∀ (g : X → ℝ), Measurable g → (∀ y, 0 ≤ g y) →
        ∀ L ≥ 0, (∀ y, ‖g y‖ ≤ L) → ∀ R > 0, R^dw ≤ t/2 →
          BackwardCylinder.oscillation
            (fun q : ℝ × X ↦ HeatInitialProfile.value μ p g q.1 q.2) dw t z (δ*R) ≤
          ρ * BackwardCylinder.oscillation
            (fun q : ℝ × X ↦ HeatInitialProfile.value μ p g q.1 q.2) dw t z R := by
  obtain ⟨ε,δ,ρ,hε,hε1,hδ,hδ1,hgap,hρ,hρ1,hstep⟩ :=
    SourceCylinderOscillation.step (I := Bool) μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU hr hdim hCV heat
  refine ⟨δ,ρ,hδ,hδ1.trans (by norm_num),hρ,hρ1,?_⟩
  intro t ht z g hg hgn L hL hgb R hR hRt
  let u := fun q : ℝ × X ↦ HeatInitialProfile.value μ p g q.1 q.2
  let ξ := t - (ε*R)^dw
  have hpow : (ε*R)^dw ≤ R^dw :=
    Real.rpow_le_rpow (mul_pos hε hR).le (by nlinarith) (zero_lt_one.trans hdw).le
  have hξ : 0 < ξ := by dsimp only [ξ]; linarith
  have hgapR : 0 < (ε*R)^dw - (δ*R)^dw := by
    rw [Real.mul_rpow hε.le hR.le, Real.mul_rpow hδ.le hR.le]
    nlinarith [mul_pos hgap (Real.rpow_pos_of_pos hR dw)]
  have hub := HeatProfileOscillation.bounds μ p heat g hgn L hgb
  have hbounded := BackwardCylinder.bounded_image u 0 L hub dw t z R
  let m := sInf (u '' BackwardCylinder.domain dw t z R)
  let M := sSup (u '' BackwardCylinder.domain dw t z R)
  have hregion : ∀ s ∈ Icc ξ (ξ+(ε*R)^dw), ∀ y, dist y z < R →
      m ≤ HeatInitialProfile.value μ p g s y ∧ HeatInitialProfile.value μ p g s y ≤ M := by
    intro s hs y hy
    change sInf (u '' BackwardCylinder.domain dw t z R) ≤ u (s,y) ∧
      u (s,y) ≤ sSup (u '' BackwardCylinder.domain dw t z R)
    apply BoundedOscillation.point_bounds u _ hbounded.2 hbounded.1
    change t - (max 0 R)^dw ≤ s ∧ s ≤ t ∧ dist y z ≤ max 0 R
    rw [max_eq_right hR.le]
    dsimp only [ξ] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2], hy.le⟩
  apply BoundedOscillation.le_of_pairs u _ (BackwardCylinder.nonempty dw t z (δ*R))
  intro q hq v hv
  let Q (b : Bool) := if b then q else v
  have hQ (b : Bool) : Q b ∈ BackwardCylinder.domain dw t z (δ*R) := by
    cases b
    · exact hv
    · exact hq
  have hQ' (b : Bool) : t-(δ*R)^dw ≤ (Q b).1 ∧ (Q b).1 ≤ t ∧ dist (Q b).2 z ≤ δ*R := by
    simpa only [BackwardCylinder.domain, max_eq_right (mul_pos hδ hR).le, Set.mem_ofPred_eq]
      using hQ b
  let τ := fun b : Bool ↦ ((Q b).1-ξ).toNNReal
  let χ := fun b : Bool ↦ (Q b).2
  have hτ (b : Bool) : (τ b : ℝ) = (Q b).1-ξ := by
    apply Real.coe_toNNReal
    dsimp only [ξ]
    linarith [(hQ' b).1]
  have hlo (b : Bool) : (ε*R)^dw - (δ*R)^dw ≤ (τ b : ℝ) := by
    rw [hτ]
    dsimp only [ξ]
    linarith [(hQ' b).1]
  have hhi (b : Bool) : (τ b : ℝ) ≤ (ε*R)^dw := by
    rw [hτ]
    dsimp only [ξ]
    linarith [(hQ' b).2.1]
  have hχ (b : Bool) : dist (χ b) z ≤ δ*R := (hQ' b).2.2
  have hs := hstep z R hR ξ hξ g hg hgn L hL hgb m M hregion τ χ hlo hhi hχ true false
  have htime (b : Bool) : ξ + (τ b : ℝ) = (Q b).1 := by rw [hτ]; ring
  rw [htime true, htime false] at hs
  change |HeatInitialProfile.value μ p g q.1 q.2 -
    HeatInitialProfile.value μ p g v.1 v.2| ≤ ρ*(M-m)
  simpa only [Q, χ, Bool.false_eq_true, ite_false, ite_true] using hs

end BCCK.SourceHeatCylinderOscillation
