module
public import BCCK.SampleL2TimeSections
public import BCCK.GivenRandomizeSections
public import BCCK.WhiteHeatPriorKernel
public import BCCK.WhiteHeatRowSupport
public import BCCK.WhiteChaosJointField
/-! # Exact original heat-lift sample coefficients at every order

Canonical time/sample/spatial Fubini sections and actual original prior-kernel
identities identify every chronological heat lift with its literal original
heat-times-chaos coefficient. The strict temporal cutoff is proved from the
actual deterministic row support. Product-a.e. identities use genuine strong
measurability of the original chaos terms, rather than joint evaluation of
arbitrary chosen nested L² representatives. No target identity is assumed.
-/

@[expose] public section
open MeasureTheory UniformSpace Set
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteHeatSampleCoefficients
section Generic
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [Q.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω Q) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))

private theorem coefficient_sample_sections (n : ℕ) (w : GivenChronologicalRows.Value D basis n) :
    letI : IsProbabilityMeasure Q := D.gaussian.isProbabilityMeasure
    ∀ᵐ y ∂μ,
      (fun ω ↦ HilbertIntegrandFubini.equivalence (H := ℝ) μ Q
        (GivenChronologicalRows.coefficient D basis n w) (y,ω)) =ᵐ[Q]
        (GivenChronologicalCreation.orderedIntegral D basis n
          (WhiteSpatialPriorRows.sections μ w y) :
          Ω → ℝ) := by
  have : IsProbabilityMeasure Q := D.gaussian.isProbabilityMeasure
  have he := WhiteSpatialPriorRows.actual_coefficient_diagram μ D basis n w
  have hs := NestedL2Sections.hilbert_sections
    (H := GivenChronologicalCreation.Kernel D basis n) μ Q
    (GivenChronologicalCreation.orderedIntegral D basis n) (WhiteSpatialPriorRows.sections μ w)
  filter_upwards [hs] with y hs
  exact Filter.EventuallyEq.trans (Filter.Eventually.of_forall (fun ω ↦
    congrArg (fun f : Lp ℝ 2 (μ.prod Q) ↦ f (y,ω)) he)) hs
end Generic

section Source
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r))
  (hr : r < 1) (hC : 0 ≤ C) (β : ℝ)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω Q) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))


variable [Q.IsComplete]
local notation "Time" => PAM.HilbertStepEnergy.timeMeasure
local notation "OK" => WhiteHeatChronologicalRows.orderedKernel μ p hp hn hmass hsym hCK
  r C hu hr hC β u₀ h₀ hb D basis
local notation "Ksrc" => WhiteSourceChaosSum.kernels μ p hp hn hmass hsym hCK
  r C hu hr hC β u₀ h₀ hb

/-- Inside the horizon the original heat lift has its exact original chaos coefficient. -/
theorem sample_inside (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :
    letI : IsProbabilityMeasure Q := D.gaussian.isProbabilityMeasure
    ∀ᵐ s : ℝ≥0 ∂Time, ∀ hs : 0 < (s : ℝ), (s : ℝ) < t →
      ∀ᵐ y ∂μ,
        SampleL2Sections.equivalence Time Q μ
          (GivenChronologicalCreation.lift D basis n (OK n t ht x)).val (s,y) =
          (β * p (t-(s:ℝ)) x y) • HilbertWienerTransport.integral D basis n
            (Ksrc (s:ℝ) hs y n) := by
  have : IsProbabilityMeasure Q := D.gaussian.isProbabilityMeasure
  let h := OK n t ht x
  have hSample := SampleL2TimeSections.of_time_sections Time Q μ
    (GivenChronologicalCreation.lift D basis n h).val
    (fun s ↦ GivenChronologicalRows.coefficient D basis n
      (GivenChronologicalRows.row D basis n h s))
    (GivenRandomizeSections.lift_sections D basis n h)
  have hInside := PositiveTimeL2Equivalence.measurePreserving_coe.quasiMeasurePreserving.ae
    (WhiteHeatPriorKernel.coefficient_inside μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis n t ht x)
  filter_upwards [hSample,hInside] with s hSample hInside hs hst
  let w := GivenChronologicalRows.row D basis n h s
  have hcs := coefficient_sample_sections μ D basis n w
  filter_upwards [hSample,hcs,hInside hs hst] with y hSample hcs hInside
  have hVec := (congrArg (fun q : ℝ≥0 ↦ GivenChronologicalCreation.orderedIntegral D basis n
      (WhiteSpatialPriorRows.sections μ (GivenChronologicalRows.row D basis n h q) y))
    (show (s : ℝ).toNNReal = s from Real.toNNReal_coe)).symm.trans hInside
  apply Lp.ext
  filter_upwards [hSample,hcs] with ω hSample hcs
  exact hSample.trans (hcs.trans (congrArg (fun v : Lp ℝ 2 Q ↦ v ω) hVec))
/-- Outside the strict horizon its genuine sample class is zero. -/
theorem sample_outside (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :
    letI : IsProbabilityMeasure Q := D.gaussian.isProbabilityMeasure
    ∀ᵐ s : ℝ≥0 ∂Time, ¬(0 < (s : ℝ) ∧ (s : ℝ) < t) →
      ∀ᵐ y ∂μ,
        SampleL2Sections.equivalence Time Q μ
          (GivenChronologicalCreation.lift D basis n (OK n t ht x)).val (s,y) = 0 := by
  have : IsProbabilityMeasure Q := D.gaussian.isProbabilityMeasure
  let h := OK n t ht x
  have hSample := SampleL2TimeSections.of_time_sections Time Q μ
    (GivenChronologicalCreation.lift D basis n h).val
    (fun s ↦ GivenChronologicalRows.coefficient D basis n
      (GivenChronologicalRows.row D basis n h s))
    (GivenRandomizeSections.lift_sections D basis n h)
  have hOutside := WhiteHeatRowSupport.row_zero_outside_nn μ p hp hn hmass hsym hCK
    r C hu hr hC β u₀ h₀ hb D basis n t ht x
  filter_upwards [hSample,hOutside] with s hSample hOutside hout
  have hrzero := hOutside (by simpa only [NNReal.coe_pos] using hout)
  have hc : HilbertIntegrandFubini.equivalence (H := ℝ) μ Q
      (GivenChronologicalRows.coefficient D basis n
        (GivenChronologicalRows.row D basis n h s)) = 0 := by
    rw [hrzero, map_zero, map_zero]
  have hz := Measure.ae_ae_of_ae_prod (Lp.coeFn_zero ℝ 2 (μ.prod Q))
  filter_upwards [hSample,hz] with y hSample hz
  apply Lp.ext
  filter_upwards [hSample,hz,Lp.coeFn_zero ℝ 2 Q] with ω hSample hz hzQ
  exact hSample.trans ((congrArg (fun v : Lp ℝ 2 (μ.prod Q) ↦ v (y,ω)) hc).trans
    (hz.trans hzQ.symm))
/-- The original all-order chaos coefficient with its exact outer β and strict cutoff. -/
def curve (n : ℕ) (t : ℝ) (x : X) (q : ℝ≥0 × X) : Lp ℝ 2 Q :=
  if hs : 0 < (q.1 : ℝ) ∧ (q.1 : ℝ) < t then
    (β * p (t-(q.1:ℝ)) x q.2) • HilbertWienerTransport.integral D basis n
      (Ksrc (q.1:ℝ) hs.1 q.2 n)
  else 0

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- Actual positive-parameter chaos measurability gives the genuine cutoff coefficient. -/
theorem stronglyMeasurable_curve (n : ℕ) (t : ℝ) (x : X) :
    StronglyMeasurable (curve μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis n t x) := by
  classical
  let S : Set (ℝ≥0 × X) := {q | 0 < (q.1 : ℝ) ∧ (q.1 : ℝ) < t}
  have hS : MeasurableSet S := by
    exact (measurableSet_lt measurable_const (measurable_coe_nnreal_real.comp measurable_fst)).inter
      (measurableSet_lt (measurable_coe_nnreal_real.comp measurable_fst) measurable_const)
  have hf := WhiteChaosJointField.stronglyMeasurable_term μ p hp hn hmass hsym hCK
    r C hu hr hC β u₀ h₀ hb D basis n
  have hm : Measurable (fun q : S ↦
      (⟨((q.val.1 : ℝ),q.val.2),q.property.1⟩ : WhiteChaosJointField.Parameter X)) := by
    fun_prop
  have hc : Measurable (fun q : S ↦ β * p (t-(q.val.1:ℝ)) x q.val.2) := by
    exact measurable_const.mul (hp.comp
      ((measurable_const.sub (measurable_coe_nnreal_real.comp
        (measurable_fst.comp measurable_subtype_coe))).prodMk
        (measurable_const.prodMk (measurable_snd.comp measurable_subtype_coe))))
  exact StronglyMeasurable.dite (hc.stronglyMeasurable.smul (hf.comp_measurable hm))
    stronglyMeasurable_const hS

/-- The literal coefficient equals the canonical reordered original lift, product-a.e. -/
theorem sample_eq_curve (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :
    letI : IsProbabilityMeasure Q := D.gaussian.isProbabilityMeasure
    ∀ᵐ q ∂PAM.HilbertStepEnergy.timeMeasure.prod μ,
      SampleL2Sections.equivalence Time Q μ
        (GivenChronologicalCreation.lift D basis n (OK n t ht x)).val q =
      curve μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis n t x q := by
  classical
  have : IsProbabilityMeasure Q := D.gaussian.isProbabilityMeasure
  have hleft := Lp.stronglyMeasurable (SampleL2Sections.equivalence Time Q μ
    (GivenChronologicalCreation.lift D basis n (OK n t ht x)).val)
  have hright := stronglyMeasurable_curve μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb D basis n t x
  apply (Measure.ae_prod_iff_ae_ae (hleft.measurableSet_eq_fun hright)).2
  have hi := sample_inside μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb D basis n t ht x
  have ho := sample_outside μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb D basis n t ht x
  filter_upwards [hi,ho] with s hi ho
  by_cases hs : 0 < (s:ℝ) ∧ (s:ℝ) < t
  · filter_upwards [hi hs.1 hs.2] with y hy
    simpa only [curve, dite_eq_left hs] using hy
  · filter_upwards [ho hs] with y hy
    simpa only [curve, dite_eq_right hs] using hy
end Source
end BCCK.WhiteHeatSampleCoefficients
