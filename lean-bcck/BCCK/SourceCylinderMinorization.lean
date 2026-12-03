module
public import BCCK.CylinderGeometry
public import BCCK.SourceBallHuntNearDiagonal

/-! A genuine original killed-kernel minorant on every inner backward cylinder.
All scale constants precede radius, center, time and endpoints. -/
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.SourceCylinderMinorization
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
local notation "F" => SourceBallHuntDensityMeasurable.kernel p P B

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp in
/-- The proved source variable-time LLE supplies one common R^(-dh) minorant,
for all times between the two genuine backward-cylinder slices. -/
theorem bound (hr : 0 ≤ r) (dh : ℝ) (hdim : dw*r = dh) :
    ∃ ε δ a : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1/4 ∧ 0 < ε^dw - δ^dw ∧ 0 < a ∧
      ∀ (z : X) (R : ℝ), 0 < R → ∀ x v, dist x z ≤ δ*R → dist v z ≤ δ*R →
        ∀ t : ℝ≥0, (ε*R)^dw - (δ*R)^dw ≤ (t : ℝ) → (t : ℝ) ≤ (ε*R)^dw →
          a*R^(-dh) ≤ F z (R/2) t x v := by
  obtain ⟨θ,hθ,_hθ1,hbound⟩ := SourceBallHuntNearDiagonal.lower_bound μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper hp hr
  obtain ⟨ε,δ,hε,hε1,hδ,hδ1,hgap,hnear,htime⟩ :=
    CylinderGeometry.exists_scales θ dw hθ hdw.le
  let a := (c/2)*Real.exp (-C)
  have ha : 0 < a := mul_pos (half_pos hcv) (Real.exp_pos _)
  refine ⟨ε,δ,a,hε,hε1,hδ,hδ1,hgap,ha,?_⟩
  intro z R hR x v hx hv t hlo hhi
  have hgeo := CylinderGeometry.scaled_bounds θ dw ε δ R hR hε hδ hgap hnear htime
  have ht0 : (0 : ℝ) < t := hgeo.1.trans_le hlo
  have ht : 0 < t := ht0
  have hpoints := CylinderGeometry.point_conditions dw δ R (t : ℝ)
    (zero_lt_one.trans hdw).le hR hδ1 (hgeo.2.1.trans hlo) x v z hx hv
  have hsmall : (t : ℝ) ≤ θ*(R/4)^dw := hhi.trans hgeo.2.2
  have hK := hbound x z (R/2) t ht (R/4) (by positivity) v
    hpoints.1 hpoints.2.1 hsmall hpoints.2.2
  have hRtime : (t : ℝ) ≤ R^dw := by
    apply hhi.trans
    apply Real.rpow_le_rpow (mul_pos hε hR).le _ (zero_lt_one.trans hdw).le
    nlinarith
  have hpow : R^(-dh) ≤ (t : ℝ)^(-r) := by
    have hh := Real.rpow_le_rpow_of_nonpos ht0 hRtime (neg_nonpos.mpr hr)
    rw [← Real.rpow_mul hR.le, show dw*(-r) = -dh by nlinarith [hdim]] at hh
    exact hh
  exact (mul_le_mul_of_nonneg_left hpow ha.le).trans hK

end BCCK.SourceCylinderMinorization
