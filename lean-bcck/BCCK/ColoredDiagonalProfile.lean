module
public import BCCK.IndependentSigmaSpatialMoments
public import BCCK.ColoredExtendedIntervalKernel
public import BCCK.ColoredKernelProfileOperatorLaw
public import BCCK.ColoredProfileMoments
public import BCCK.ColoredNonnegativeKernel

/-! # Exact original colored kernel and profile moment smoothing -/

@[expose] public section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.ColoredDiagonalProfile
open FundamentalWhiteJoint ColoredNonnegativeKernel

variable {X A Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mA : MeasurableSpace A] [mΩ : MeasurableSpace Ω]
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

local notation "K" => ColoredNonnegativeKernel.kernel μ p heat β r dw c C
  hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "G" => ColoredExtendedIntervalKernel.kernel μ p heat β r dw c C
  hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "Aug" => fun a t ↦ PAM.IndependenceCompletion.augment (D.supportedSigma (Ioo a t)) P
local notation "mX" => (inferInstance : MeasurableSpace X)
local notation "σ" => HeatProfileDilation.scale (1/(dw-1)) (c/2) C
local notation "prof" => ColoredHeatProfileSupermultiplicative.profile p dw c C
local notation "M" => ColoredHeatProfileSupermultiplicative.moment μ p heat β r dw c C
  hdw hc hC γ hγ h2γr hD hl hu D basis

def earlier (q : (X × X) × Ω) : ℝ≥0∞ := G 0 1 le_rfl zero_lt_one ((q.1.2,q.1.1),q.2)
def later (T : ℝ) (hT : 0 < T) (o : X) (q : X × Ω) : ℝ≥0∞ :=
  G 1 (1+T) zero_le_one (by linarith) ((o,q.1),q.2)
local notation "E" => earlier μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "L" => later μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis

theorem measurable_earlier :
    @Measurable _ _ (MeasurableSpace.prod (MeasurableSpace.prod mX mX) (Aug 0 1)) _ E := by
  have h := ColoredExtendedIntervalKernel.measurable_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
    D basis 0 1 le_rfl zero_lt_one
  exact h.comp ((measurable_fst.snd.prodMk measurable_fst.fst).prodMk measurable_snd)

theorem measurable_earlier_ambient : Measurable E := by
  have h := ColoredExtendedIntervalKernel.measurable_kernel_ambient μ p heat β r dw c C
    hdw hc hC γ hγ h2γr hD hl hu
    D basis 0 1 le_rfl zero_lt_one
  exact h.comp ((measurable_fst.snd.prodMk measurable_fst.fst).prodMk measurable_snd)

theorem measurable_later (T : ℝ) (hT : 0 < T) (o : X) :
    @Measurable _ _ (MeasurableSpace.prod mX (Aug 1 (1+T))) _ (L T hT o) := by
  have h := ColoredExtendedIntervalKernel.measurable_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
    D basis 1 (1+T) zero_le_one (by linarith)
  exact h.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

include s hB hp hlaw hadapt hsmp hstart hβ in
theorem average_diagonal_ae (T : ℝ) (hT : 0 < T) (o : X) :
    (fun ω ↦ ConditionalSpatialMoments.average μ E o (L T hT o) (ω,ω)) =ᵐ[P]
      fun ω ↦ K 0 (1+T) le_rfl (by linarith) ((o,o),ω) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let EK : (X × X) × Ω → ℝ≥0∞ := fun q ↦ K 0 1 le_rfl zero_lt_one ((q.1.2,q.1.1),q.2)
  have hEK : Measurable EK :=
    (ColoredNonnegativeKernel.measurable_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      D basis 0 1 le_rfl zero_lt_one).comp
      ((measurable_fst.snd.prodMk measurable_fst.fst).prodMk measurable_snd)
  have hE := KernelAverageCongruence.row μ P E EK
    (measurable_earlier_ambient μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis) hEK o
    (fun y ↦ ColoredExtendedIntervalKernel.kernel_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      D basis 0 1 le_rfl zero_lt_one y o)
  have hL := KernelAverageCongruence.row μ P (G 1 (1+T) zero_le_one (by linarith))
    (K 1 (1+T) zero_le_one (by linarith))
    (ColoredExtendedIntervalKernel.measurable_kernel_ambient μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      D basis 1 (1+T) zero_le_one (by linarith))
    (ColoredNonnegativeKernel.measurable_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      D basis 1 (1+T) zero_le_one (by linarith)) o
    (ColoredExtendedIntervalKernel.kernel_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      D basis 1 (1+T) zero_le_one (by linarith) o)
  have hc' := ColoredNonnegativeKernel.compose_kernel μ p heat s Q B hB hp hlaw ℱ hadapt hsmp hstart
    β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis 0 1 (1+T) le_rfl zero_lt_one (by linarith) o o
  filter_upwards [hE,hL,hc'] with ω hE hL hc'
  change (∫⁻ y, G 0 1 le_rfl zero_lt_one ((y,o),ω)*
    G 1 (1+T) zero_le_one (by linarith) ((o,y),ω) ∂μ) = _
  rw [hc']
  apply lintegral_congr_ae
  filter_upwards [hE,hL] with y hyE hyL
  change G 0 1 le_rfl zero_lt_one ((y,o),ω) = K 0 1 le_rfl zero_lt_one ((y,o),ω) at hyE
  rw [hyE,hyL,mul_comm]

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem interval_le (a t : ℝ) : Aug a t ≤ mΩ :=
  @PAM.IndependenceCompletion.augment_le Ω mΩ P _ (D.supportedSigma (Ioo a t))
    (D.supportedSigma_le (Ioo a t))

include s hB hp hlaw hadapt hsmp hstart hβ in
theorem diagonal_smoothing (q : ℝ) (hq : 1 ≤ q) :
    ∃ k : ℝ, 0 < k ∧ ∀ (T : ℝ) (hT : 0 < T) (o : X),
      (∫⁻ ω, K 0 (1+T) le_rfl (by linarith) ((o,o),ω)^q ∂P) ≤
        ∫⁻ ω, (ENNReal.ofReal k * (∫⁻ y, prof o y * L T hT o (y,ω) ∂μ))^q ∂P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  obtain ⟨A,R,hA,hR,hMom⟩ := ColoredKernelMoment.kernel_moment
    μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu D basis q hq
  let k := A*Real.exp R
  have hk : 0 < k := mul_pos hA (Real.exp_pos _)
  refine ⟨k,hk,?_⟩
  intro T hT o
  have hσ : 0 < σ := HeatProfileDilation.scale_pos _ _ _ (half_pos hc) hC
  have hpM : Measurable (fun y : X ↦ p σ o y) :=
    heat.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  let H : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (k*p σ o y)
  have hH : Measurable H := (measurable_const.mul hpM).ennreal_ofReal
  have hpPos (y : X) : 0 < p σ o y :=
    (mul_pos (mul_pos hc (Real.rpow_pos_of_pos hσ _)) (Real.exp_pos _)).trans_le (hl σ hσ o y)
  have hH0 (y : X) : H y ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (mul_pos hk (hpPos y))
  have hPoint (y : X) : (∫⁻ ω, E ((o,y),ω)^q ∂P) ≤ H y^q := by
    have hE := ColoredExtendedIntervalKernel.kernel_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      D basis 0 1 le_rfl zero_lt_one y o
    have hM := hMom 0 1 le_rfl zero_lt_one y o
    have hsym := heat.symmetric σ y o
    have hh : (∫⁻ ω, E ((o,y),ω)^q ∂P) =
        ∫⁻ ω, K 0 1 le_rfl zero_lt_one ((y,o),ω)^q ∂P :=
      lintegral_congr_ae (hE.mono (fun _ h ↦ congrArg (· ^ q) h))
    rw [hh]
    simpa only [sub_zero,mul_one,hsym,H,k] using hM
  have hd : Disjoint (Ioo 1 (1+T)) (Ioo 0 1) := by
    apply Set.disjoint_left.mpr
    intro z hz hw
    exact (not_lt_of_gt hz.1) hw.2
  have hi := OriginalIntervalIndependence.independent_augmented D
    measurableSet_Ioo measurableSet_Ioo hd
  have hU := IndependentSigmaSpatialMoments.upper μ P (interval_le μ p heat γ D 1 (1+T))
    (interval_le μ p heat γ D 0 1) hi E
    (measurable_earlier μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis) o
    (L T hT o) (measurable_later μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis T hT o)
    H hH hH0 (fun _ ↦ ENNReal.ofReal_ne_top) q hq hPoint
  have hEq := average_diagonal_ae μ p heat s Q B hB hp hlaw ℱ hadapt hsmp hstart
    β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis T hT o
  refine (lintegral_congr_ae (hEq.mono (fun _ h ↦ congrArg (· ^ q) h))).ge.trans (hU.trans_eq ?_)
  apply lintegral_congr
  intro ω
  apply congrArg (· ^ q)
  have hLω : Measurable (fun y : X ↦ L T hT o (y,ω)) :=
    (measurable_later μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis T hT o).comp
      (measurable_id.prodMk measurable_const)
  simp only [H,ENNReal.ofReal_mul hk.le,mul_assoc]
  exact lintegral_const_mul _ (hpM.ennreal_ofReal.mul hLω)

theorem later_profile_moment (T : ℝ) (hT : 0 < T) (o : X) (q : ℝ) :
    (∫⁻ ω, (∫⁻ y, prof o y * L T hT o (y,ω) ∂μ)^q ∂P) = M o q T := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hVersion := ColoredExtendedIntervalKernel.profile_ae μ p heat β r dw c C
    hdw hc hC γ hγ h2γr hD hl hu D basis 1 (1+T) zero_le_one (by linarith) (prof o) o
  have hEq : (fun ω ↦ ∫⁻ y, prof o y * L T hT o (y,ω) ∂μ) =ᵐ[P]
      fun ω ↦ NonnegativeKernelOperator.apply μ (K 1 (1+T) zero_le_one (by linarith))
        (prof o) (o,ω) := by
    filter_upwards [hVersion] with ω hω
    exact (lintegral_congr (fun y ↦ mul_comm _ _)).trans hω
  have hProf := ColoredHeatProfileSupermultiplicative.measurable_profile μ p heat dw c C o
  have hStat := ColoredKernelProfileOperatorLaw.stationary μ p heat β r dw c C
    hdw hc hC γ hγ h2γr hD hl hu D basis 1 (1+T) zero_le_one (by linarith) o (prof o) hProf
  have hLaw := (hStat.comp
    (measurable_id.pow_const q : Measurable (fun z : ℝ≥0∞ ↦ z^q))).lintegral_eq
  simp only [Function.comp_apply,id_eq] at hLaw
  have he : 1+T-1 = T := by ring
  have heK : K 0 (1+T-1) le_rfl (by linarith) = K 0 T le_rfl hT := by
    congr 1
  rw [heK] at hLaw
  exact (lintegral_congr_ae (hEq.mono (fun _ h ↦ congrArg (· ^ q) h))).trans
    (hLaw.symm.trans (ColoredHeatProfileSupermultiplicative.moment_posTime μ p heat
      β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis o q T hT).symm)

include s hB hp hlaw hadapt hsmp hstart hβ in
/-- The original diagonal colored kernel is controlled by the literal heat-profile moment.
The constant depends on the real moment order, and is uniform over positive time and space. -/
theorem bound (q : ℝ) (hq : 1 ≤ q) :
    ∃ k : ℝ, 0 < k ∧ ∀ (T : ℝ) (hT : 0 < T) (o : X),
      (∫⁻ ω, K 0 (1+T) le_rfl (by linarith) ((o,o),ω)^q ∂P) ≤
        ENNReal.ofReal k ^ q * M o q T := by
  obtain ⟨k,hk,hBound⟩ := diagonal_smoothing μ p heat s Q B hB hp hlaw ℱ hadapt hsmp hstart
    β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis q hq
  refine ⟨k,hk,?_⟩
  intro T hT o
  refine (hBound T hT o).trans_eq ?_
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ q)]
  have hL : Measurable (fun z : X × Ω ↦ prof o z.1 * L T hT o z) := by
    have hm := (measurable_later μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis T hT o).mono
      (MeasurableSpace.prod_mono le_rfl (interval_le μ p heat γ D 1 (1+T))) le_rfl
    exact ((ColoredHeatProfileSupermultiplicative.measurable_profile μ p heat dw c C o).comp
      measurable_fst).mul hm
  have hI : Measurable (fun ω ↦ (∫⁻ y, prof o y * L T hT o (y,ω) ∂μ)^q) :=
    hL.lintegral_prod_left.pow_const q
  rw [lintegral_const_mul _ hI,later_profile_moment μ p heat β r dw c C
    hdw hc hC γ hγ h2γr hD hl hu D basis T hT o q]
end BCCK.ColoredDiagonalProfile
