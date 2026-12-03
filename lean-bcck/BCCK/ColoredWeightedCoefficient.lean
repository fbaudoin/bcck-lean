module
public import BCCK.FiniteL2IntegralRepresentative
public import BCCK.ColoredHeatPriorPotential
/-!
# Scalar representatives of weighted original colored chaos coefficients

The genuine prior construction yields Bochner-integrable L²(P) coefficient
curves for each original integrable spatial weight. Their integrals retain the
literal jointly measurable chaos-field representatives on the same original P.
The spatial measure need not be finite; the retained finite measure is P.
-/
@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
namespace BCCK.ColoredWeightedCoefficient
open scoped TensorProduct
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2 * γ < r) (hC : 0 ≤ C)
  (hD : 0 < 1 + 2 * γ - r)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable)))




local notation "Kers" => ColoredSourceChaosSum.kernels μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β
local notation "I" => HilbertWienerTransport.integral D basis

/-- Every original L¹ spatial weight gives a genuine Bochner L¹(L²(P))
coefficient curve, including the original scalar chaos at order zero. -/
theorem integrable_weighted_coefficient (s : ℝ) (hs : 0 < s) (n : ℕ)
    (w : X → ℝ) (hw : Integrable w μ) :
    Integrable (fun y ↦ w y • I n (Kers s hs y n)) μ := by
  have h :=
    (GivenChronologicalCreation.orderedIntegral D basis n).toContinuousLinearMap.integrable_comp
    (ColoredHeatPriorFamily.integrable_weighted μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis s hs n w hw)
  simpa only [LinearIsometry.coe_toContinuousLinearMap, map_smul,
    ColoredHeatPriorFamily.kernels_integral] using h

/-- The actual L²(P) Bochner integral has the literal scalar spatial-integral
representative a.e. on the original sample space; no pointwise section assumption
is added. -/
theorem weighted_coefficient_integral_ae (s : ℝ) (hs : 0 < s) (n : ℕ)
    (w : X → ℝ) (hmw : Measurable w) (hw : Integrable w μ) :
    (∫ y, w y • I n (Kers s hs y n) ∂μ : Lp ℝ 2 P) =ᵐ[P]
      (fun ω ↦ ∫ y, w y * ColoredChaosJointField.termField μ p k r C hu γ hγ hγr hC hD
        u₀ h₀ hb β D basis n ((⟨(s,y),hs⟩ : ColoredChaosJointField.Parameter X),ω) ∂μ) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  apply FiniteL2IntegralRepresentative.integral_ae μ P _
    (fun q : X × Ω ↦ w q.1 * ColoredChaosJointField.termField μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis n ((⟨(s,q.1),hs⟩ : ColoredChaosJointField.Parameter X),q.2))
    (integrable_weighted_coefficient μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis
      s hs n w hw)
  · have hm : Measurable (fun q : X × Ω ↦
        ((⟨(s,q.1),hs⟩ : ColoredChaosJointField.Parameter X),q.2)) := by fun_prop
    exact (hmw.comp measurable_fst).mul
      ((ColoredChaosJointField.measurable_termField μ p k r C hu γ hγ hγr hC hD
        u₀ h₀ hb β D basis n).comp hm)
  · apply ae_of_all
    intro y
    have hf := ColoredChaosJointField.termField_ae μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis n (⟨(s,y),hs⟩ : ColoredChaosJointField.Parameter X)
    filter_upwards [hf, Lp.coeFn_smul (w y) (I n (Kers s hs y n))] with ω hf hw
    change (w y • I n (Kers s hs y n)) ω = w y * I n (Kers s hs y n) ω at hw
    exact hw.trans (congrArg (w y * ·) hf.symm)

end BCCK.ColoredWeightedCoefficient
