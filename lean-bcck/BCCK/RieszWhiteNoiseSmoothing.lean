module
public import BCCK.RieszTemporalRealization
public import BCCK.WhiteNoiseSpace
public import BCCK.IsonormalIsometryLaw

/-! # Spatial Riesz smoothing of given white noise -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

namespace BCCK.RieszWhiteNoiseSmoothing

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] (μ : Measure X) [SigmaFinite μ]
  (γ : ℝ) (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  {P : Measure Ω} (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)

local notation "H" => RieszSobolev.Sobolev μ γ p hp
local notation "J" => RieszSobolev.realization μ γ p hp
/-- Apply the spatial Riesz realization sectionwise to the colored time-space test. -/
def testIsometry : RieszTemporalRealization.Space μ γ p hp →ₗᵢ[ℝ] WhiteNoiseSpace.Space μ :=
  HilbertFieldRealization.nested TemporalNoise.timeMeasure μ J

local notation "K" => testIsometry μ γ p hp

/-- Precompose the given white noise with the actual spatial realization on temporal tests. -/
def colored : IsonormalData.Data H Ω P where
  W f := D.W (K f)
  measurable f := D.measurable (K f)
  gaussian := D.gaussian.comp_right K
  centered f := D.centered (K f)
  pairing f g := (D.pairing (K f) (K g)).trans (LinearIsometry.inner_map_map K f g)
  add_ae f g := by
    rw [map_add]
    exact D.add_ae (K f) (K g)
  smul_ae a f := by
    rw [map_smul]
    exact D.smul_ae a (K f)

/-- Evaluation of the constructed colored noise is the literal original white observation. -/
theorem eval (f : TemporalNoise.Space H) (ω : Ω) :
    (colored μ γ p hp D).W f ω = D.W (K f) ω := rfl

/-- The smoothing is spatial on original positive-time sections. -/
theorem sections (f : TemporalNoise.Space H) :
    ((K f : WhiteNoiseSpace.Space μ) : ℝ → Lp ℝ 2 μ) =ᵐ[TemporalNoise.timeMeasure]
      fun t ↦ J (f t) :=
  HilbertFieldRealization.nestedLinear_ae TemporalNoise.timeMeasure μ J f

/-- Any separately given colored noise has the same joint law over all actual test indices. -/
theorem joint_law {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    (A : IsonormalData.Data H Ω' P') :
    IdentDistrib (fun ω f ↦ (colored μ γ p hp D).W f ω) (fun ω f ↦ A.W f ω) P P' := by
  let B := colored μ γ p hp D
  exact PAM.GaussianProcessLaw.joint B.W A.W B.gaussian A.gaussian B.centered A.centered
    (fun f g ↦ (IsonormalIsometryLaw.covariance B f g).trans
      (IsonormalIsometryLaw.covariance A f g).symm) B.measurable A.measurable

end BCCK.RieszWhiteNoiseSmoothing
