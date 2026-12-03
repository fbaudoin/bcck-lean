module
public import BCCK.ColoredCompositionSeries
public import BCCK.FundamentalColoredInterval
public import BCCK.CompositionCoefficientMajorant
public import BCCK.TemporalShiftComposition
public import BCCK.WienerIsometryTransport

/-! # The uniform colored composition majorant on absolute time intervals -/

@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredCompositionMajorant
open FundamentalWhiteJoint

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data
    (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space
    (RieszSobolev.Sobolev μ γ p heat.measurable)))
local notation "J" => TemporalExtension.shift (H := RieszSobolev.Sobolev μ γ p heat.measurable)
local notation "Shift" => fun (b : ℝ) (hb : 0 ≤ b) ↦ IsonormalTimeTransport.data D (J b hb)
local notation "I" => fun d ↦ FundamentalColoredWiener.term μ p heat β r dw c C hc hC γ hγ h2γr hD hu d basis
local notation "K" => FundamentalColoredTensor.kernel μ p β heat.measurable heat.nonneg
  heat.mass heat.symmetric heat.chapman γ r C hγ h2γr hC.le hD
  (FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu)
local notation "σ" => HeatProfileDilation.scale (1/(dw-1)) (c/2) C

/-- The actual order-`n` coefficient on the absolute interval `(b,t)`. -/
def intervalCoefficient (b t : ℝ) (hb : 0 ≤ b) (hbt : b < t) (n : ℕ) (x y : X) : Lp ℝ 2 P :=
  I (Shift b hb) n (t-b) (sub_pos.mpr hbt) x y

local notation "Iabs" => intervalCoefficient μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis

omit [BorelSpace X] [SecondCountableTopology X] in
/-- The coefficient is the Wiener integral under the original noise of the translated
symmetric kernel. The time translation acts in every tensor slot. -/
theorem intervalCoefficient_eq_integral (b t : ℝ) (hb : 0 ≤ b) (hbt : b < t)
    (n : ℕ) (x y : X) :
    Iabs b t hb hbt n x y = HilbertWienerTransport.integral D basis n
      (HilbertTensorTransport.symmetricMap (J b hb) n (K n (t-b) (sub_pos.mpr hbt) x y)) :=
  WienerIsometryTransport.integral D basis (J b hb) n _

omit [BorelSpace X] [SecondCountableTopology X] in
/-- Degree zero is exactly the heat kernel for the elapsed time. -/
theorem intervalCoefficient_zero_ae (b t : ℝ) (hb : 0 ≤ b) (hbt : b < t) (x y : X) :
    (Iabs b t hb hbt 0 x y : Ω → ℝ) =ᵐ[P] fun _ ↦ p (t-b) x y := by
  change (HilbertWienerTransport.integral (Shift b hb) basis 0 (K 0 (t-b) (sub_pos.mpr hbt) x y) :
    Ω → ℝ) =ᵐ[P] fun _ ↦ p (t-b) x y
  rw [FundamentalColoredMean.kernel_zero μ p heat β r dw c C hc hC γ hγ h2γr hD hu]
  exact HilbertWienerTransport.integral_zero_ae (Shift b hb) basis _

include hdw hl in
/-- The absolute-interval coefficients sum in original L² to the jointly measurable field. -/
theorem interval_sum (b t : ℝ) (hb : 0 ≤ b) (hbt : b < t) (x y : X) :
    ∃ v : Lp ℝ 2 P, HasSum (fun n ↦ Iabs b t hb hbt n x y) v ∧
      (fun ω ↦ FundamentalColoredInterval.field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
        D basis b hb (⟨(t-b,(x,y)),sub_pos.mpr hbt⟩,ω)) =ᵐ[P] (v : Ω → ℝ) :=
  ⟨_, FundamentalColoredSum.hasSum_value μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      (Shift b hb) basis (t-b) (sub_pos.mpr hbt) x y,
    FundamentalColoredJoint.field_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      (Shift b hb) basis ⟨(t-b,(x,y)),sub_pos.mpr hbt⟩⟩

omit [BorelSpace X] [SecondCountableTopology X] in
private theorem intervalCoefficient_norm (b t : ℝ) (hb : 0 ≤ b) (hbt : b < t)
    (n : ℕ) (x y : X) : ‖Iabs b t hb hbt n x y‖ = ‖I D n (t-b) (sub_pos.mpr hbt) x y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [intervalCoefficient, FundamentalColoredWiener.term, HilbertWienerTransport.norm_integral_sq]

include hdw hl in
/-- One constant in the displayed double sum works for all absolute intervals and endpoints. -/
theorem uniform_bound : ∃ M : ℝ, 0 < M ∧
    ∀ (b a t : ℝ) (hb : 0 ≤ b) (ha : b < a) (ht : a < t) (x y : X),
      let early : ℕ → X → ℝ := fun n z ↦ ‖Iabs b a hb ha n z y‖
      let late : ℕ → X → ℝ := fun n z ↦ ‖Iabs a t (hb.trans ha.le) ht n x z‖
      Integrable (fun z ↦ (∑' n, early n z) * (∑' n, late n z)) μ ∧
      HasSum (fun ij : ℕ × ℕ ↦ ∫ z, late ij.1 z * early ij.2 z ∂μ)
        (∫ z, (∑' n, early n z) * (∑' n, late n z) ∂μ) ∧
      (∑' ij : ℕ × ℕ, ∫ z, late ij.1 z * early ij.2 z ∂μ) ≤
        M * Real.exp (M * (t-b)) * p (σ * (t-b)) x y := by
  obtain ⟨A,R,hA,hR,h⟩ := FundamentalColoredSeries.summable_norm μ p heat β r dw c C
    hdw hc hC γ hγ h2γr hD hl hu D basis 2 one_le_two
  let M := max (A ^ 2) R
  have hM : 0 < M := hR.trans_le (le_max_right _ _)
  refine ⟨M, hM, ?_⟩
  intro b a t hb ha ht x y
  let early : ℕ → X → ℝ := fun n z ↦ ‖Iabs b a hb ha n z y‖
  let late : ℕ → X → ℝ := fun n z ↦ ‖Iabs a t (hb.trans ha.le) ht n x z‖
  let earlyParam : X → Parameter X := fun z ↦ ⟨(a-b,(z,y)),sub_pos.mpr ha⟩
  let lateParam : X → Parameter X := fun z ↦ ⟨(t-a,(x,z)),sub_pos.mpr ht⟩
  have me (n : ℕ) : Measurable (early n) :=
    (((FundamentalColoredJoint.stronglyMeasurable_term μ p heat β r dw c C hc hC γ hγ h2γr hD hu
      (Shift b hb) basis n).comp_measurable (show Measurable earlyParam by fun_prop)).norm).measurable
  have ml (n : ℕ) : Measurable (late n) :=
    (((FundamentalColoredJoint.stronglyMeasurable_term μ p heat β r dw c C hc hC γ hγ h2γr hD hu
      (Shift a (hb.trans ha.le)) basis n).comp_measurable (show Measurable lateParam by fun_prop)).norm).measurable
  have he (z : X) : Summable (fun n ↦ early n z) ∧
      (∑' n, early n z) ≤ (A * Real.exp (R * (a-b))) * p (σ * (a-b)) z y := by
    simp only [early, intervalCoefficient_norm]
    simpa only [ENNReal.ofReal_ofNat, lpNorm, ← Lp.norm_def] using (h (a-b) (sub_pos.mpr ha) z y).2
  have hlate (z : X) : Summable (fun n ↦ late n z) ∧
      (∑' n, late n z) ≤ (A * Real.exp (R * (t-a))) * p (σ * (t-a)) x z := by
    simp only [late, intervalCoefficient_norm]
    simpa only [ENNReal.ofReal_ofNat, lpNorm, ← Lp.norm_def] using (h (t-a) (sub_pos.mpr ht) x z).2
  have hσ := HeatProfileDilation.scale_pos (1/(dw-1)) (c/2) C (half_pos hc) hC
  have hbound := CompositionCoefficientMajorant.integrate μ p heat σ A R (a-b) (t-a)
    hσ hA.le (sub_pos.mpr ha) (sub_pos.mpr ht) x y early late me ml
    (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _) he hlate
  rw [show (a-b)+(t-a) = t-b by ring] at hbound
  refine ⟨hbound.1,hbound.2.1,hbound.2.2.trans ?_⟩
  have hbt : 0 < t-b := sub_pos.mpr (ha.trans ht)
  have hExp : Real.exp (R*(t-b)) ≤ Real.exp (M*(t-b)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hbt.le)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (le_max_left _ _) hExp (Real.exp_pos _).le hM.le)
    (heat.nonneg _ (mul_pos hσ hbt) x y)

include hdw hl in
/-- The zero-start estimate for supported coefficient curves, specialized from the uniform bound. -/
theorem bound (a T : ℝ) (ha : 0 < a) (haT : a < T) (x y : X) :
    let E := ColoredSplitSupportedSeries.early μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis a ha y
    let L := ColoredSplitSupportedSeries.late μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis a T ha haT x
    ∃ A R : ℝ, 0 ≤ A ∧ 0 ≤ R ∧
      Integrable (fun z ↦ (∑' n, ‖E n z‖)*(∑' m, ‖L m z‖)) μ ∧
      (∫ z, (∑' n, ‖E n z‖)*(∑' m, ‖L m z‖) ∂μ) ≤ A*Real.exp (R*T)*p (σ*T) x y := by
  obtain ⟨M,hM,h⟩ := uniform_bound μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
  have h := h 0 a T le_rfl ha haT x y
  have shift_zero : IsonormalTimeTransport.data D (J 0 le_rfl) = D := by
    rw [TemporalShiftComposition.shift_zero, TemporalShiftComposition.data_id]
  simp only [intervalCoefficient, shift_zero, sub_zero] at h
  exact ⟨M,M,hM.le,hM.le,h.1,h.2.1.tsum_eq.ge.trans h.2.2⟩

end BCCK.ColoredCompositionMajorant
