module
public import BCCK.IndependentProfilePairIndep
public import BCCK.ColoredSelectedProfileIndependence
public import BCCK.ColoredPositiveKernelLaws
public import BCCK.ColoredKernelMoment
public import BCCK.ColoredNonnegativeKernel

/-! # The original colored restricted-profile moment versus the true diagonal kernel

Actual selected interval profile-code independence and reversal/stationarity give the pair law.
Initial finite mass moments are DERIVED on every finite spatial restriction from genuine heat
profile bounds. Original same-noise diagonal composition then bounds the overlap. Every real
q≥1 is retained and no finite-overlap or desired-comparison premise is supplied.
-/

@[expose] public section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory ProbabilityTheory Set Filter UniformSpace
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.ColoredRestrictedPair
open FundamentalWhiteJoint ColoredNonnegativeKernel

variable {X A Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mA : MeasurableSpace A] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (Q : X → Measure A) [∀ x, IsProbabilityMeasure (Q x)]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ E : Set X, MeasurableSet E →
    (Q x).real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (ℱ : Filtration ℝ≥0 mA) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState Q ℱ B)
  (hstart : ∀ x, ∀ᵐ ω ∂Q x, B 0 ω = x)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hβ : 0 ≤ β)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))

local notation "K" =>
  ColoredNonnegativeKernel.kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "Shift" => fun a ha ↦ IsonormalTimeTransport.data D (TemporalExtension.shift a ha)
local notation "End" => fun d b T hT ↦ FundamentalColoredProfileLaw.endpoint μ p heat β r dw c C
  hdw hc hC γ hγ h2γr hD hl hu d basis b T hT
local notation "MEnd" => fun d b hb T hT ↦
  FundamentalColoredProfileLaw.measurable_endpoint μ p heat β r dw c C
  hdw hc hC γ hγ h2γr hD hl hu d basis b hb T hT

/-- The actual later row, before nonnegative ENNReal reading. -/
def later (t : ℝ) (ht : 0 < t) (o : X) (q : X × Ω) : ℝ :=
  max 0 (End (Shift t ht.le) (fun z ↦ (o,z)) t ht q)
/-- The actual earlier column on its original strict time interval. -/
def earlier (t : ℝ) (ht : 0 < t) (o : X) (q : X × Ω) : ℝ :=
  max 0 (End (Shift 0 le_rfl) (fun z ↦ (z,o)) t ht q)
/-- The actual original zero-start row. -/
def initial (t : ℝ) (ht : 0 < t) (o : X) (q : X × Ω) : ℝ :=
  max 0 (End (Shift 0 le_rfl) (fun z ↦ (o,z)) t ht q)
local notation "L" => later μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "E" => earlier μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "F" => initial μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis

theorem measurable_later (t : ℝ) (ht : 0 < t) (o : X) : Measurable (L t ht o) :=
  measurable_const.max (MEnd (Shift t ht.le) (fun z ↦ (o,z)) (by fun_prop) t ht)
theorem measurable_earlier (t : ℝ) (ht : 0 < t) (o : X) : Measurable (E t ht o) :=
  measurable_const.max (MEnd (Shift 0 le_rfl) (fun z ↦ (z,o)) (by fun_prop) t ht)
theorem measurable_initial (t : ℝ) (ht : 0 < t) (o : X) : Measurable (F t ht o) :=
  measurable_const.max (MEnd (Shift 0 le_rfl) (fun z ↦ (o,z)) (by fun_prop) t ht)

theorem later_kernel (t : ℝ) (ht : 0 < t) (o : X) (q : X × Ω) :
    ENNReal.ofReal (L t ht o q) = K t (t+t) ht.le (by linarith) ((o,q.1),q.2) := by
  unfold later ColoredNonnegativeKernel.kernel ColoredEndpointPositivity.nonnegative
    FundamentalColoredInterval.field FundamentalColoredProfileLaw.endpoint
  simp only [add_sub_cancel_left]

theorem earlier_kernel (t : ℝ) (ht : 0 < t) (o : X) (q : X × Ω) :
    ENNReal.ofReal (E t ht o q) = K 0 t le_rfl ht ((q.1,o),q.2) := by
  unfold earlier ColoredNonnegativeKernel.kernel ColoredEndpointPositivity.nonnegative
    FundamentalColoredInterval.field FundamentalColoredProfileLaw.endpoint
  simp only [sub_zero]

theorem initial_kernel (t : ℝ) (ht : 0 < t) (o : X) (q : X × Ω) :
    ENNReal.ofReal (F t ht o q) = K 0 t le_rfl ht ((o,q.1),q.2) := by
  unfold initial ColoredNonnegativeKernel.kernel ColoredEndpointPositivity.nonnegative
    FundamentalColoredInterval.field FundamentalColoredProfileLaw.endpoint
  simp only [sub_zero]

variable (ν : Measure X) [SFinite ν]
local instance : MeasurableSpace (KernelProfileDecoder.Code ν) := borel _
local instance : BorelSpace (KernelProfileDecoder.Code ν) := ⟨rfl⟩
local notation "ML" => measurable_later μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "ME" => measurable_earlier μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "MF" => measurable_initial μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis

theorem independent_profiles (t : ℝ) (ht : 0 < t) (o : X) :
    @IndepFun Ω (KernelProfileDecoder.Code ν) (KernelProfileDecoder.Code ν) _ (borel _) (borel _)
      (KernelProfileLaw.profile ν (L t ht o) (ML t ht o))
      (KernelProfileLaw.profile ν (E t ht o) (ME t ht o)) P := by
  have hd : Disjoint (Ioo t (t+t)) (Ioo 0 (0+t)) := by
    apply Set.disjoint_left.mpr
    intro z hz hw
    exact (not_lt_of_gt hz.1) (by simpa only [zero_add] using hw.2)
  exact ColoredSelectedProfileIndependence.independent μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
    D basis ν (fun z ↦ (o,z)) (by fun_prop) (fun z ↦ (z,o)) (by fun_prop)
    t t 0 t ht.le ht le_rfl ht hd

theorem identical_profiles (t : ℝ) (ht : 0 < t) (o : X) :
    @IdentDistrib Ω Ω (KernelProfileDecoder.Code ν) _ _ (borel _)
      (KernelProfileLaw.profile ν (L t ht o) (ML t ht o))
      (KernelProfileLaw.profile ν (E t ht o) (ME t ht o)) P P := by
  have hs := ColoredPositiveKernelLaws.stationary μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
    D basis ν (fun z ↦ (o,z)) (by fun_prop) t t ht.le ht
  have hr := ColoredPositiveKernelLaws.reversal μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
    D basis ν (fun z ↦ (o,z)) (by fun_prop) 0 t le_rfl ht
  exact hs.symm.trans hr

theorem initial_later_mass_law (t : ℝ) (ht : 0 < t) (o : X) :
    IdentDistrib (fun ω ↦ ∫⁻ z, ENNReal.ofReal (F t ht o (z,ω)) ∂ν)
      (fun ω ↦ ∫⁻ z, ENNReal.ofReal (L t ht o (z,ω)) ∂ν) P P := by
  have hs := ColoredPositiveKernelLaws.stationary μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
    D basis ν (fun z ↦ (o,z)) (by fun_prop) t t ht.le ht
  have h := KernelProfileDecoder.identDistrib_average ν (fun _ ↦ 1) measurable_const
    (F t ht o) (MF t ht o) (L t ht o) (ML t ht o) P P hs
  simpa only [mul_one] using h

theorem initial_later_moment (t : ℝ) (ht : 0 < t) (o : X) (q : ℝ) :
    (∫⁻ ω, (∫⁻ z, ENNReal.ofReal (F t ht o (z,ω)) ∂ν)^q ∂P) =
      ∫⁻ ω, (∫⁻ z, ENNReal.ofReal (L t ht o (z,ω)) ∂ν)^q ∂P := by
  have h := initial_later_mass_law μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis ν t ht o
  exact (h.comp (measurable_id.pow_const q)).lintegral_eq

/-- A finite original spatial restriction has finite moments, derived from actual kernel bounds. -/
theorem finite_later_moment (hν : ν univ ≠ ∞) (t : ℝ) (ht : 0 < t) (o : X)
    (q : ℝ) (hq : 1 ≤ q) :
    (∫⁻ ω, (∫⁻ z, ENNReal.ofReal (L t ht o (z,ω)) ∂ν)^q ∂P) ≠ ∞ := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  obtain ⟨A,R,hA,hR,hM⟩ := ColoredKernelMoment.kernel_moment
    μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu D basis q hq
  let σ := HeatProfileDilation.scale (1/(dw-1)) (c/2) C
  let τ := σ*t
  have hτ : 0 < τ := mul_pos
    (HeatProfileDilation.scale_pos (1/(dw-1)) (c/2) C (half_pos hc) hC) ht
  let H : X → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (A*Real.exp (R*t)*p τ o z)
  have hpM : Measurable (fun z : X ↦ p τ o z) :=
    heat.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hH : Measurable H := (measurable_const.mul hpM).ennreal_ofReal
  have hpPos (z : X) : 0 < p τ o z :=
    (mul_pos (mul_pos hc (Real.rpow_pos_of_pos hτ _)) (Real.exp_pos _)).trans_le (hl τ hτ o z)
  have hH0 (z : X) : H z ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr
    (mul_pos (mul_pos hA (Real.exp_pos _)) (hpPos z))
  have hHfin (z : X) : H z ≠ ∞ := ENNReal.ofReal_ne_top
  have hPoint (z : X) : (∫⁻ ω, K t (t+t) ht.le (by linarith) ((o,z),ω)^q ∂P) ≤ H z^q := by
    simpa only [add_sub_cancel_left,H,τ,σ] using hM t (t+t) ht.le (by linarith) o z
  have hAvg := PositiveIntegralMoment.kernel_moment ν P q hq (K t (t+t) ht.le (by linarith))
    (ColoredNonnegativeKernel.measurable_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      D basis t (t+t) ht.le (by linarith)) o H (fun _ ↦ 1) hH measurable_const hH0 hHfin hPoint
  simp only [NonnegativeKernelOperator.apply,mul_one] at hAvg
  let J := A*Real.exp (R*t)*(C*τ^(-r))
  have hBnd (z : X) : H z ≤ ENNReal.ofReal J := ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left
      (SubGaussianKernelBounds.uniform_upper p r dw c C hc.le hC.le hu τ hτ o z) (by positivity))
  have hInt : (∫⁻ z, H z ∂ν) ≤ ν univ * ENNReal.ofReal J := by
    calc
      _ ≤ ∫⁻ _z : X, ENNReal.ofReal J ∂ν := lintegral_mono hBnd
      _ = _ := by simp only [lintegral_const,mul_comm]
  have hIntfin : (∫⁻ z, H z ∂ν) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hν ENNReal.ofReal_ne_top) hInt
  have hfin := ne_top_of_le_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hq) hIntfin) hAvg
  simpa only [later_kernel] using hfin

include s hB hp hlaw hadapt hsmp hstart hβ in
/-- The actual original restricted independent overlap is dominated by the full diagonal kernel. -/
theorem overlap_bound (hν₀ : ν univ ≠ 0) (hνfin : ν univ ≠ ∞) (hνle : ν ≤ μ)
    (t : ℝ) (ht : 0 < t) (o : X) (q : ℝ) (hq : 1 ≤ q) :
    (∫⁻ ω, (∫⁻ z, ENNReal.ofReal (F t ht o (z,ω)) ∂ν)^q ∂P) ≤ (ν univ)^(q/2) *
      (∫⁻ ω, K 0 (t+t) le_rfl (by linarith) ((o,o),ω)^q ∂P)^(1/2:ℝ) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hfin := finite_later_moment μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis ν hνfin t ht o q hq
  have hpair := IndependentProfilePairIndep.code_law ν P
    (L t ht o) (E t ht o) (ML t ht o) (ME t ht o)
    (independent_profiles μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis ν t ht o)
    (identical_profiles μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis ν t ht o)
    q hq hν₀ hνfin hfin
  have hm := IndependentProfilePairLaw.moment_of_inverse_norm _ _ _ hν₀ hνfin q
    (zero_lt_one.trans_le hq) hpair
  rw [← initial_later_moment μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis ν t ht o q] at hm
  have hc' := ColoredNonnegativeKernel.compose_kernel μ p heat s Q B hB hp hlaw ℱ hadapt hsmp hstart
    β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis 0 t (t+t) le_rfl ht (by linarith) o o
  have hy : ∀ᵐ ω ∂P,
      (∫⁻ z, ENNReal.ofReal (L t ht o (z,ω))*ENNReal.ofReal (E t ht o (z,ω)) ∂ν) ≤
        K 0 (t+t) le_rfl (by linarith) ((o,o),ω) := by
    filter_upwards [hc'] with ω hω
    rw [hω]
    simp_rw [later_kernel,earlier_kernel]
    exact lintegral_mono' hνle le_rfl
  have hY := lintegral_mono_ae (hy.mono (fun ω h ↦
    ENNReal.rpow_le_rpow h (zero_le_one.trans hq)))
  exact hm.trans (mul_le_mul_right (ENNReal.rpow_le_rpow hY
    (by norm_num : 0 ≤ (1/2:ℝ))) ((ν univ)^(q/2)))

/-- The finite restriction mass is exactly the original indicator-profile averaging operator. -/
theorem initial_indicator (S : Set X) (hS : MeasurableSet S) (t : ℝ) (ht : 0 < t) (o : X) (ω : Ω) :
    (∫⁻ z in S, ENNReal.ofReal (F t ht o (z,ω)) ∂μ) =
      NonnegativeKernelOperator.apply μ (K 0 t le_rfl ht) (S.indicator (fun _ ↦ 1)) (o,ω) := by
  simp_rw [initial_kernel]
  change (∫⁻ z in S, K 0 t le_rfl ht ((o,z),ω) ∂μ) =
    ∫⁻ z, K 0 t le_rfl ht ((o,z),ω) * S.indicator (fun _ ↦ 1) z ∂μ
  rw [← lintegral_indicator hS]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ S
  · simp only [indicator_of_mem hz,mul_one]
  · simp only [indicator_of_notMem hz,mul_zero]

include s hB hp hlaw hadapt hsmp hstart hβ in
/-- The actual original colored restricted-profile moment is bounded by its double-time diagonal. -/
theorem restricted_bound (S : Set X) (hS : MeasurableSet S) (hS₀ : μ S ≠ 0) (hSfin : μ S ≠ ∞)
    (t : ℝ) (ht : 0 < t) (o : X) (q : ℝ) (hq : 1 ≤ q) :
    (∫⁻ ω, NonnegativeKernelOperator.apply μ (K 0 t le_rfl ht)
      (S.indicator (fun _ ↦ 1)) (o,ω)^q ∂P) ≤ (μ S)^(q/2) *
      (∫⁻ ω, K 0 (t+t) le_rfl (by linarith) ((o,o),ω)^q ∂P)^(1/2:ℝ) := by
  have hν₀ : (μ.restrict S) univ ≠ 0 := by simpa only [Measure.restrict_apply_univ] using hS₀
  have hνfin : (μ.restrict S) univ ≠ ∞ := by simpa only [Measure.restrict_apply_univ] using hSfin
  have h := overlap_bound μ p heat s Q B hB hp hlaw ℱ hadapt hsmp hstart
    β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis (μ.restrict S)
    hν₀ hνfin Measure.restrict_le_self t ht o q hq
  have hmass (ω : Ω) := initial_indicator μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
    D basis S hS t ht o ω
  simpa only [Measure.restrict_apply_univ,hmass] using h
end BCCK.ColoredRestrictedPair
