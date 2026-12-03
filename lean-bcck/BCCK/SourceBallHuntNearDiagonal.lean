module
public import BCCK.SourceBallHuntDensityMeasurable
public import BCCK.SourceBallHuntLower
/-!
# Literal original killed-density lower bounds near the diagonal

The finite original exit integral identifies the actual untruncated real
Hunt density with the previously proved extended density at every interior
point. A structural variable-time/gap lower bound gives exactly the source
squared core at time (epsilon R)^dw. No killed lower bound is a premise.
-/
@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.SourceBallHuntNearDiagonal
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

variable [SecondCountableTopology X]
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
local notation "hn" => SourceBallKilledSemigroup.nonneg p r dw c C hcv hlower
local notation "F" => SourceBallHuntDensityMeasurable.kernel p P B
include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp in
theorem lower_bound (hr : 0 ≤ r) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ (x z : X) (R : ℝ) (t : ℝ≥0), 0 < t →
      ∀ δ > 0, ∀ v, dist x z < R → δ ≤ R-dist v z →
      (t : ℝ) ≤ θ*δ^dw → dist x v^dw ≤ (t : ℝ) →
        (c/2)*Real.exp (-C)*(t : ℝ)^(-r) ≤ F z R t x v := by
  obtain ⟨θ,hθ,hθ1,hbound⟩ := SourceBallHuntLower.lower_bound μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper hr
  refine ⟨θ,hθ,hθ1,?_⟩
  intro x z R t ht δ hδ v hx hgap htime hnear
  have hv : dist v z < R := by linarith
  have he : ENNReal.ofReal (F z R t x v) = BallHuntDensity.lawDensity (P x) p B x z R t v := by
    have hi := BallExitRealError.source_ofReal_integral ℱ B hadapt z R t p hp hn
      μ P hsmp hc r dw c C hr hdw hcv hCv hlaw hlower hupper x v hx hv
    have hnonneg := integral_nonneg_of_ae
      (BallExitRealError.value_nonneg (P x) ℱ B hadapt z R t (hc x) p hn v)
    rw [SourceBallHuntDensityMeasurable.kernel,Set.indicator_of_mem hx,Set.indicator_of_mem hv,
      BallContinuousHuntRepresentative.kernel,ENNReal.ofReal_sub _ hnonneg,hi]
    rfl
  have hh := hbound x z R t ht δ hδ v hx hgap htime hnear
  rw [← he] at hh
  rcases ENNReal.ofReal_le_ofReal_iff'.mp hh with h|h
  · exact h
  · have hpos : 0 < (c/2)*Real.exp (-C)*(t : ℝ)^(-r) := by positivity
    exact False.elim (not_le_of_gt hpos h)
include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp in
theorem source_bound (hr : 0 ≤ r) (dh : ℝ) (hdim : dw*r=dh) :
    ∃ ε k : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < k ∧ ∀ (z : X) (R : ℝ), 0 < R →
      ∀ x y, dist x z < ε^2*R → dist y z < ε^2*R →
        k*(ε*R)^(-dh) ≤ F z R (Real.toNNReal ((ε*R)^dw)) x y := by
  obtain ⟨θ,hθ,hθ1,hbound⟩ := lower_bound μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp hr
  let ε := θ^(1/dw)/2
  have hdw0 : 0 < dw := zero_lt_one.trans hdw
  have hε : 0 < ε := half_pos (Real.rpow_pos_of_pos hθ _)
  have hε1 : ε ≤ 1/2 := div_le_div_of_nonneg_right
    (Real.rpow_le_one hθ.le hθ1 (one_div_nonneg.mpr hdw0.le)) (by norm_num)
  let k := (c/2)*Real.exp (-C)
  have hk : 0 < k := mul_pos (half_pos hcv) (Real.exp_pos _)
  refine ⟨ε,k,hε,by linarith,hk,?_⟩
  intro z R hR x y hx hy
  let t : ℝ≥0 := ⟨(ε*R)^dw,(Real.rpow_pos_of_pos (mul_pos hε hR) _).le⟩
  have hteq : Real.toNNReal ((ε*R)^dw)=t :=
    Real.toNNReal_of_nonneg (Real.rpow_pos_of_pos (mul_pos hε hR) dw).le
  rw [hteq]
  have ht : 0 < t := Real.rpow_pos_of_pos (mul_pos hε hR) _
  have hcore_le : ε^2*R ≤ ε*R/2 := by
    nlinarith [mul_le_mul_of_nonneg_right hε1 (mul_pos hε hR).le]
  have hεR : ε*R ≤ R/2 := by
    nlinarith [mul_le_mul_of_nonneg_right hε1 hR.le]
  have hxR : dist x z < R := by nlinarith
  have hgap : R/2 ≤ R-dist y z := by nlinarith
  have htime : (t : ℝ) ≤ θ*(R/2)^dw := by
    change (ε*R)^dw ≤ _
    have he : ε*R=θ^(1/dw)*(R/2) := by dsimp [ε]; ring
    rw [he,Real.mul_rpow (Real.rpow_pos_of_pos hθ _).le (half_pos hR).le]
    have hi : (θ^(1/dw))^dw=θ := by rw [one_div,Real.rpow_inv_rpow hθ.le hdw0.ne']
    rw [hi]
  have hnear : dist x y^dw ≤ (t : ℝ) := by
    have htri := dist_triangle x z y
    rw [dist_comm z y] at htri
    have hdist : dist x y ≤ ε*R := by linarith
    exact Real.rpow_le_rpow dist_nonneg hdist hdw0.le
  have hh := hbound x z R t ht (R/2) (half_pos hR) y hxR hgap htime hnear
  have hscale : (t : ℝ)^(-r)=(ε*R)^(-dh) := by
    change ((ε*R)^dw)^(-r)=(ε*R)^(-dh)
    rw [← Real.rpow_mul (mul_pos hε hR).le]
    congr 1
    nlinarith [hdim]
  simpa only [hscale] using hh
end BCCK.SourceBallHuntNearDiagonal
