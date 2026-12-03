module
public import BCCK.WhiteHeatPhysicalTarget
public import BCCK.WhiteHeatCreationSum
public import BCCK.L2SectionLimit
public import BCCK.WhiteHeatSampleCoefficients
/-! # Actual original white heat mild identity

The SAME original chronological creation series has sample sections equal to
β times the literal physical heat integrand of the constructed chaos field.
Genuine section and global series convergence identify the two predictable
classes. The SAME original Itô integral then yields the mild equation for every
positive terminal parameter. The original law, noise, field and heat kernels
remain unchanged. No mild equation, target identity, nonzero coupling or
competitor moment envelope is assumed. The zero terminal case and full-class
uniqueness are separate obligations.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteHeatMildIdentity

private theorem identify_of_section_series {A E V : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (ν : Measure A)
    (L : E →L[ℝ] Lp V 2 ν) (u : ℕ → E) (U : E) (hu : HasSum u U) (v : Lp V 2 ν)
    (hv : ∀ᵐ q ∂ν, HasSum (fun n ↦ L (u n) q) (v q)) : L U = v := by
  exact Lp.ext (L2SectionLimit.ae_eq_of_hasSum ν _ _ _ (L.hasSum hu) hv)

private theorem identify_subtype_series {A H V : Type*} [MeasurableSpace A]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (ν : Measure A)
    (S : Submodule ℝ H) (e : H ≃ₗᵢ[ℝ] Lp V 2 ν)
    (u : ℕ → S) (U : S) (hu : HasSum u U) (v : Lp V 2 ν)
    (hv : ∀ᵐ q ∂ν, HasSum (fun n ↦ e (u n).val q) (v q)) : e U.val = v := by
  exact identify_of_section_series ν
    (e.toLinearIsometry.toContinuousLinearMap.comp S.subtypeₗᵢ.toContinuousLinearMap)
    u U hu v hv

private theorem subtype_eq_of_sample {H E : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ H) (e : H ≃ₗᵢ[ℝ] E) (u v : S) (b : E) (c : ℝ)
    (hu : e u.val = c • b) (hv : e v.val = b) : u = c • v := by
  apply Subtype.ext
  apply e.injective
  exact hu.trans ((map_smul e c v.val).trans (congrArg (fun z : E ↦ c • z) hv)).symm

/-- Actual canonical sample convergence identifies the scaled original subtype sum. -/
theorem identify_scaled_subtype_series {A H V : Type*} [MeasurableSpace A]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (ν : Measure A)
    (S : Submodule ℝ H) (e : H ≃ₗᵢ[ℝ] Lp V 2 ν)
    (u : ℕ → S) (U : S) (hu : HasSum u U) (v : S) (b : Lp V 2 ν) (c : ℝ)
    (hv : e v.val = b)
    (hs : ∀ᵐ q ∂ν, HasSum (fun n ↦ e (u n).val q) ((c • b) q)) : U = c • v :=
  subtype_eq_of_sample S e U v b c (identify_subtype_series ν S e u U hu (c • b) hs) hv

/-- The actual linear image of a creation sum gives its mild algebraic identity. -/
theorem linear_mild_identity {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (u v : E) (a b : F) (c : ℝ)
    (hu : L u = a - b) (hv : u = c • v) : a = b + c • L v := by
  rw [hv, map_smul] at hu
  exact (eq_sub_iff_add_eq.mp hu).symm.trans (add_comm _ _)

/-- Actual original L² class equalities imply the original scalar AE equation. -/
theorem mild_ae_of_classes {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (u m z : Lp ℝ 2 P) (F Z : Ω → ℝ) (a c : ℝ)
    (hu : u = m + c • z) (hf : F =ᵐ[P] u) (hm : m =ᵐ[P] fun _ ↦ a)
    (hz : z =ᵐ[P] Z) : F =ᵐ[P] fun ω ↦ a + c * Z ω := by
  filter_upwards [hf, hm, hz, Lp.coeFn_add m (c • z), Lp.coeFn_smul c z] with ω hf hm hz ha hs
  rw [hu, ha, Pi.add_apply, hm, hs, Pi.smul_apply, smul_eq_mul, hz] at hf
  exact hf

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧ (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r))
  (hr : r < 1) (hC : 0 ≤ C) (β : ℝ)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

local notation "Time" => PAM.HilbertStepEnergy.timeMeasure
local notation "OK" => WhiteHeatChronologicalRows.orderedKernel μ p hp hn hmass hsym hCK
  r C hu hr hC β u₀ h₀ hb D basis
local notation "Γ" => GivenChronologicalCreation.lift D basis
local notation "B" => WhiteHeatPhysicalTarget.target μ p hp hn hmass hsym hCK r C hu hr hC
  β u₀ h₀ hb D basis
local notation "BS" => WhiteHeatPhysicalTarget.sample μ p hp hn hmass hsym hCK r C hu hr hC
  β u₀ h₀ hb D basis
local notation "CV" => WhiteHeatSampleCoefficients.curve μ p hp hn hmass hsym hCK r C hu hr hC
  β u₀ h₀ hb D basis
local notation "K" => WhiteSourceChaosSum.kernels μ p hp hn hmass hsym hCK r C hu hr hC
  β u₀ h₀ hb
local notation "V" => WhiteSourceChaosSum.value μ p hp hn hmass hsym hCK r C hu hr hC
  β u₀ h₀ hb D basis
local notation "I" => HilbertWienerTransport.integral D basis
local notation "Ξ" => SampleL2Sections.equivalence Time P μ

/-- All actual chronological heat coefficients sum to the literal physical sample target. -/
theorem sample_series (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :
    letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    ∀ᵐ q ∂(Time).prod μ,
      HasSum (fun n ↦ Ξ (Γ n (OK n (T : ℝ) hT x)).val q) ((β • BS T hT x) q) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hc : ∀ᵐ q ∂(Time).prod μ, ∀ n : ℕ,
      Ξ (Γ n (OK n (T : ℝ) hT x)).val q = CV n (T : ℝ) x q := by
    apply ae_all_iff.mpr
    intro n
    exact WhiteHeatSampleCoefficients.sample_eq_curve μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis n (T : ℝ) hT x
  have hi := WhiteHeatPhysicalTarget.sample_inside μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb D basis T hT x
  have ho := WhiteHeatPhysicalTarget.sample_outside μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb D basis T hT x
  filter_upwards [hc,hi,ho,Lp.coeFn_smul β (BS T hT x)] with q hc hi ho hscale
  by_cases hq : 0 < (q.1 : ℝ) ∧ (q.1 : ℝ) < (T : ℝ)
  · have hs := (WhiteSourceChaosSum.hasSum_value μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis (q.1 : ℝ) hq.1 q.2).const_smul (β * p ((T : ℝ)-(q.1:ℝ)) x q.2)
    have he : (β • BS T hT x) q =
        (β * p ((T : ℝ)-(q.1:ℝ)) x q.2) • V (q.1 : ℝ) hq.1 q.2 := by
      rw [hscale,Pi.smul_apply,hi hq.1 hq.2,smul_smul]
    have hsum : HasSum (fun n ↦ Ξ (Γ n (OK n (T : ℝ) hT x)).val q)
        ((β * p ((T : ℝ)-(q.1:ℝ)) x q.2) • V (q.1 : ℝ) hq.1 q.2) := by
      apply hs.congr_fun
      intro n
      have hcv : CV n (T : ℝ) x q = (β * p ((T : ℝ)-(q.1:ℝ)) x q.2) •
          I n (K (q.1 : ℝ) hq.1 q.2 n) := by
        simp only [WhiteHeatSampleCoefficients.curve,dite_eq_left hq]
      exact (hc n).trans hcv
    exact Eq.mpr (congrArg (fun z : Lp ℝ 2 P ↦
      HasSum (fun n ↦ Ξ (Γ n (OK n (T : ℝ) hT x)).val q) z) he) hsum
  · have he : (β • BS T hT x) q = 0 := by
      rw [hscale,Pi.smul_apply,ho (show (q.1 : ℝ) ∉ Ioo (0 : ℝ) T from hq),smul_zero]
    have hsum : HasSum (fun n ↦ Ξ (Γ n (OK n (T : ℝ) hT x)).val q) (0 : Lp ℝ 2 P) := by
      apply (hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : Lp ℝ 2 P)) 0).congr_fun
      intro n
      have hcv : CV n (T : ℝ) x q = 0 := by
        simp only [WhiteHeatSampleCoefficients.curve,dite_eq_right hq]
      exact (hc n).trans hcv
    exact Eq.mpr (congrArg (fun z : Lp ℝ 2 P ↦
      HasSum (fun n ↦ Ξ (Γ n (OK n (T : ℝ) hT x)).val q) z) he) hsum

/-- The true original predictable creation sum is β times the SAME physical heat target. -/
abbrev predictable_eq (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :=
  letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  identify_scaled_subtype_series ((Time).prod μ) (GivenChronologicalCreation.Target D) Ξ
    (fun n ↦ Γ n (OK n (T : ℝ) hT x)) _
    (WhiteHeatCreationSum.hasSum_value μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis (T : ℝ) hT x)
    (B T hT x) (BS T hT x) β
    (WhiteHeatPhysicalTarget.sample_eq_target μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis T hT x)
    (sample_series μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis T hT x)

/-- The SAME original chaos sum equals its heat mean plus β times the original target integral. -/
abbrev value_eq (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :=
  linear_mild_identity (GivenChronologicalCreation.integral D basis).toLinearMap _ (B T hT x) _ _ β
    (WhiteHeatCreationSum.integral_value μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis (T : ℝ) hT x)
    (predictable_eq μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis T hT x)

/-- Every positive parameter satisfies the actual original field mild Itô equation. -/
abbrev mild_ae (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :=
  mild_ae_of_classes P _ _ _ _ _ (HeatInitialProfile.value μ p u₀ (T : ℝ) x) β
    (value_eq μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis T hT x)
    (WhiteChaosJointField.field_ae μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis (T : ℝ) hT x)
    (PAM.OrderedWienerFull.constant_ae_eq D.indexedNoise (HeatInitialProfile.value μ p u₀ (T : ℝ) x))
    (WhiteHeatPhysicalTarget.integral_target_ae μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis T hT x)

end BCCK.WhiteHeatMildIdentity
