module
public import BCCK.SourceHeatCylinderOscillation
public import BCCK.CylinderHolder
public import BCCK.SignedHeatRegularity

/-! A structural wBE exponent from the actual original heat/Hunt/Ahlfors data.
No parabolic Harnack, caloric regularity, kernel Hölder or wBE conclusion is assumed. -/
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.StructuralWeakBakryEmery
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


local notation "F" => SourceBallHuntDensityMeasurable.kernel p P B
local notation "HD" => SourceBallHuntDensityMeasurable.density μ p P ℱ B hadapt hsmp hc
  r dw c C hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU
local notation "HN" => SourceBallHuntDensityMeasurable.nonneg μ p P ℱ B hadapt hsmp hc
  r dw c C hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU
local notation "HM" => SourceBallHuntDensityMeasurable.measurable_full μ p P ℱ B hadapt hsmp hc
  r dw c C hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU




include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hcV hvolL hvolU in
/-- Actual bounded nonnegative profiles have a global structural Hölder estimate. -/
theorem positive_bounded (hr : 0 ≤ r) (hdim : dw*r = dh) (hCV : 0 < CV)
    (heat : SourceHeatKernelProperties.Properties μ p) :
    ∃ κ A : ℝ, 0 < κ ∧ κ < 1 ∧ 0 < A ∧
      ∀ t > 0, ∀ (g : X → ℝ), Measurable g → (∀ y, 0 ≤ g y) →
        ∀ L ≥ 0, (∀ y, ‖g y‖ ≤ L) → ∀ x y,
          |HeatSpatialSmoothing.average μ p t g x - HeatSpatialSmoothing.average μ p t g y| ≤
            A*dist x y^κ*t^(-κ/dw)*L := by
  obtain ⟨δ,ρ,hδ,hδ1,hρ,hρ1,hcon⟩ := SourceHeatCylinderOscillation.contraction μ p P ℱ B
    hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU
      hr hdim hCV heat
  obtain ⟨κ,A,hκ,hκ1,hA,hglobal⟩ := CylinderHolder.global (X := X) δ ρ dw
    hδ hδ1 hρ hρ1 (zero_lt_one.trans hdw)
  refine ⟨κ,A,hκ,hκ1,hA,?_⟩
  intro t ht g hg hgn L hL hgb x y
  have hh := hglobal t ht x
    (fun q : ℝ × X ↦ HeatInitialProfile.value μ p g q.1 q.2) L hL
    (HeatProfileOscillation.bounds μ p heat g hgn L hgb)
    (fun R hR hRt ↦ hcon t ht x g hg hgn L hL hgb R hR hRt) y
  simpa only [HeatInitialProfile.value, ite_eq_left ht, HeatSpatialSmoothing.average,
    dist_comm y x] using hh

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hcV hvolL hvolU in
/-- The literal original L∞ wBE condition holds for a structural exponent in (0,1).
Signed test representatives and their exact essential norm are treated constructively. -/
theorem exists_estimate (hr : 0 ≤ r) (hdim : dw*r = dh) (hCV : 0 < CV)
    (heat : SourceHeatKernelProperties.Properties μ p) :
    ∃ κ A : ℝ, 0 < κ ∧ κ < 1 ∧ 0 < A ∧
      HeatSpatialSmoothing.WeakBakryEmery μ p κ dw A := by
  obtain ⟨κ,A,hκ,hκ1,hA,hbound⟩ := positive_bounded μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU hr hdim hCV heat
  exact ⟨κ,2*A,hκ,hκ1,mul_pos two_pos hA,
    SignedHeatRegularity.of_nonnegative μ p heat κ dw A hbound⟩

end BCCK.StructuralWeakBakryEmery
