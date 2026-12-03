module
public import BCCK.Parameters
public import BCCK.SourceHeatKernelProperties
public import BCCK.WhiteMildWellposedness
public import BCCK.WhiteChaosMomentRate
/-! # Actual source components imply the white mild solution and moment contracts

Ahlfors bounds derive the original measure/countability prerequisites. The same
source semigroup/generator and transition components derive all heat properties;
the literal sub-Gaussian upper bound gives the exact dh/dw diagonal estimate.
The resulting solution and moments remain on the original given-noise Ω/P.

The global kernel is the prescribed zero extension of its unchanged positive-time
values. The component records are explicit inputs: this module does not construct
or certify a complete regular Dirichlet form, associated Hunt process, or example.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.SourceWhiteMild
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) (o : X) (dh dw cμ Cμ : ℝ) (hcμ : 0 < cμ)
  (hlower : ∀ x : X, ∀ R : ℝ, 0 < R →
    ENNReal.ofReal (cμ * R ^ dh) ≤ μ (Metric.ball x R))
  (hupper : ∀ x : X, ∀ R : ℝ, 0 < R →
    μ (Metric.ball x R) ≤ ENNReal.ofReal (Cμ * R ^ dh))
  (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
  (cH CH : ℝ) (hcH : 0 < cH) (hCH : 0 < CH)
  (hl : ∀ t > 0, ∀ x y, cH * t ^ (-dh / dw) *
    Real.exp (-(CH * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ CH * t ^ (-dh / dw) *
    Real.exp (-(cH * (dist x y ^ dw / t) ^ (1 / (dw - 1)))))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  {ΩB : Type*} [MeasurableSpace ΩB] (d : SourceHeatKernelProperties.TransitionData μ p ΩB)

local notation "Σμ" => AhlforsMeasure.sigmaFinite o dh Cμ hupper
local notation "SC" =>
  AhlforsSeparability.secondCountable_of_ahlfors o dh cμ Cμ hcμ hlower hupper

local notation "k" => PositiveTimeHeat.zeroExtend p

include o dh dw cμ Cμ hcμ hlower hupper hp cH CH hcH hCH hl hu s d in
/-- The same original component data derive one complete analytic heat-kernel contract. -/
theorem kernel_properties : SourceHeatKernelProperties.Properties μ k :=
  SourceHeatKernelProperties.of_source_components μ o dh dw cμ Cμ hcμ hlower hupper
    p hp cH CH hcH hCH hl hu s d
local notation "h" => kernel_properties μ o dh dw cμ Cμ hcμ hlower hupper
  p hp cH CH hcH hCH hl hu s d

omit [MeasurableSpace X] [BorelSpace X] in
include hcH hCH hu in
/-- The actual source upper profile yields its exact positive-time diagonal heat bound. -/
theorem diagonal_upper : ∀ t > 0, ∀ x, k t x x ≤ CH * t ^ (-(dh / dw)) := by
  intro t ht x
  rw [PositiveTimeHeat.zeroExtend_of_pos p ht]
  exact SubGaussianKernelBounds.uniform_upper p (dh / dw) dw cH CH hcH.le hCH.le
    (by simpa only [neg_div] using hu) t ht x x

/-- Positive source dimensions and white recurrence give the required time-integrability range. -/
theorem white_range (hdh : 0 < dh) (hdw : 2 ≤ dw) (hrec : dh < dw) :
    0 < dh / dw ∧ dh / dw < 1 := by
  have hpos : 0 < dw := by linarith
  exact ⟨div_pos hdh hpos, (div_lt_one hpos).mpr hrec⟩

/-- The exact source alpha-zero parameter range follows from recurrence. -/
theorem white_admissible (hdh : 0 < dh) (hdw : 2 ≤ dw) (hrec : dh < dw) :
    Parameters.Admissible dh dw 0 :=
  (Parameters.white_admissible_iff hdh (by linarith : 0 < dw)).mpr hrec

/-- The reciprocal white time order is exactly the source dimensional exponent. -/
theorem critical_exponent_eq (hdw : 2 ≤ dw) :
    (1 - dh / dw)⁻¹ = dw / (dw - dh) := by
  simpa only [Parameters.timeOrder, mul_zero, add_zero, zero_add, one_mul] using
    (Parameters.growth_exponent_eq (dh := dh) (α := 0) (by linarith : 0 < dw)).symm

variable (hdh : 0 < dh) (hdw : 2 ≤ dw) (hrec : dh < dw)
  (β : ℝ) (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

local notation "hr" => And.right (white_range dh dw hdh hdw hrec)
local notation "hdiag" => diagonal_upper dh dw p cH CH hcH hCH hu
set_option quotPrecheck false in
local notation "Sol" =>
  letI : SigmaFinite μ := Σμ
  letI : SecondCountableTopology X := SC
  WhiteMildCompetitor.Solution μ k (h).measurable D basis u₀ β

/-- Actual white solution on the original given noise, with all heat contracts derived. -/
def solution : Sol := by
  letI : SigmaFinite μ := Σμ
  letI : SecondCountableTopology X := SC
  exact WhiteMildWellposedness.constructed μ k (h).measurable (h).nonneg (h).mass
    (h).symmetric (h).chapman
    (dh / dw) CH hdiag hr hCH.le β u₀ h₀ hb D basis

local notation "U" => solution μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH hcH hCH hl hu
  s d hdh hdw hrec β u₀ h₀ hb D basis

include hdh hdw hrec h₀ hb

/-- Same-class uniqueness at every fixed time and point, including time zero. -/
theorem unique (v : Sol) (T : ℝ≥0) (x : X) :
    (fun ω ↦ (U).value ((T, x), ω)) =ᵐ[P] (fun ω ↦ v.value ((T, x), ω)) := by
  let : SigmaFinite μ := Σμ
  let : SecondCountableTopology X := SC
  exact WhiteMildChaosCoefficients.unique μ k (h).measurable (h).nonneg (h).mass
    (h).symmetric (h).chapman
    (dh / dw) CH hdiag hr hCH.le β u₀ h₀ hb D basis U v T x

local notation "crit" => (fun q : ℝ ↦
  (WhiteChaosHigherMoments.whiteConstant (dh / dw) CH * (q-1) * β^2) ^ (1-dh/dw)⁻¹)
local notation "ratio" => (fun q ρ : ℝ ↦
  (q-1) * (β^2 * WhiteHeatChainEnergy.lagConstant (dh / dw) CH ρ))

/-- The exact source white critical-rate norm bound holds for every solution in this class. -/
theorem lpNorm_le (v : Sol) (q : ℝ) (hq : 2 ≤ q) (ρ : ℝ) (hρ : crit q < ρ)
    (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :
    MemLp (fun ω ↦ v.value ((T, x), ω)) (ENNReal.ofReal q) P ∧
      lpNorm (fun ω ↦ v.value ((T, x), ω)) (ENNReal.ofReal q) P ≤
        lpNorm u₀ ∞ μ * Real.exp (ρ*T/2) *
          (∑' n : ℕ, (Real.sqrt (ratio q ρ))^n) := by
  let : SigmaFinite μ := Σμ
  let : SecondCountableTopology X := SC
  have hρ0 :=
    (WhiteChaosMomentRate.critical_nonneg (dh / dw) CH β q hq hr hCH.le).trans_lt hρ
  have hratio := (WhiteChaosHigherMoments.ratio_lt_one_iff (dh / dw) CH β q hq ρ hρ0
    hr hCH.le).mpr hρ
  exact WhiteChaosHigherMoments.solution_lpNorm_le μ k (h).measurable (h).nonneg
    (h).mass (h).symmetric
    (h).chapman (dh / dw) CH hdiag hr hCH.le β u₀ h₀ hb D basis v q hq ρ hρ0 hratio T hT x

/-- Genuine finite moments are uniform in space on every bounded positive-time interval. -/
theorem finite_time_moments (v : Sol) (q : ℝ) (hq : 2 ≤ q) (T : ℝ≥0) :
    ∃ B : ℝ, ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ x : X,
      (∫ ω, |v.value ((t, x), ω)| ^ q ∂P) ≤ B := by
  let : SigmaFinite μ := Σμ
  let : SecondCountableTopology X := SC
  exact WhiteChaosMomentRate.finite_time_moments μ k (h).measurable (h).nonneg
    (h).mass (h).symmetric (h).chapman
    (dh / dw) CH hdiag hr hCH.le β u₀ h₀ hb D basis v q hq T

/-- The literal extended logarithmic upper rate has the exact white structural threshold. -/
theorem upperRate_le (v : Sol) (q : ℝ) (hq : 2 ≤ q) (x : X) :
    PAM.MomentUpperRate.upperRate (fun T ↦
      ENNReal.ofReal (∫ ω, |v.value ((T, x), ω)| ^ q ∂P)) ≤ ((q * crit q / 2 : ℝ) : EReal) := by
  let : SigmaFinite μ := Σμ
  let : SecondCountableTopology X := SC
  exact WhiteChaosMomentRate.upperRate_le_critical μ k (h).measurable (h).nonneg
    (h).mass (h).symmetric
    (h).chapman (dh / dw) CH hdiag hr hCH.le β u₀ h₀ hb D basis v q hq x

end BCCK.SourceWhiteMild
