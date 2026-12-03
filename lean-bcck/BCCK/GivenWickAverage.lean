module

public import BCCK.HilbertWienerTransport
public import PAM.WickCylinderProjection
public import PAM.OrderedWienerFullOrthogonality
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Analysis.Convex.Integral

/-! # Bounded actual Wick path averages on the original probability space -/

@[expose] public section
open MeasureTheory Filter ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.GivenWickAverage

variable {H Ω A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω] [MeasurableSpace A]
  {P : Measure Ω} (D : IsonormalData.Data H Ω P)
  (ν : Measure A) [IsFiniteMeasure ν] (v : A → TemporalNoise.Space H)
  (f : A → ℝ)

theorem law (h : TemporalNoise.Space H) :
    HasLaw (D.isometry h : Ω → ℝ) (gaussianReal 0 (‖h‖ ^ 2).toNNReal) P := by
  have hg := D.gaussian_noise.hasGaussianLaw_eval h
  have hm : (∫ ω, D.noise h ω ∂P) = 0 :=
    (integral_congr_ae (D.noise_ae h)).trans (D.centered h)
  have hv : Var[(D.noise h : Ω → ℝ); P] = ‖h‖ ^ 2 := by
    rw [variance_eq_integral (Lp.stronglyMeasurable (D.noise h)).measurable.aemeasurable, hm]
    simp only [sub_zero]
    have he := D.inner_noise h h
    rw [PAM.L2Pairing.inner_eq_integral_mul, real_inner_self_eq_norm_sq] at he
    simpa only [pow_two] using he
  refine ⟨(Lp.stronglyMeasurable (D.noise h)).aestronglyMeasurable.aemeasurable, ?_⟩
  change P.map (D.noise h) = _
  rw [hg.map_eq_gaussianReal, hm]
  congr 1
  exact (congrArg Real.toNNReal hv)

local notation "W" => PAM.WickCylinderProjection.value D.isometry (law D)

def average : Lp ℝ 2 P := ∫ a, f a • W (v a) ∂ν

theorem integrable_weighted (hv : StronglyMeasurable v)
    (R : ℝ) (hR : ∀ a, ‖v a‖ ≤ R) (hf : MemLp f ∞ ν) :
    Integrable (fun a ↦ f a • W (v a)) ν :=
  (PAM.WickCylinderProjection.integrable_value D.isometry (law D) ν v hv R hR).bdd_smul
    (lpNorm f ∞ ν) hf.aestronglyMeasurable (ae_le_lpNorm_exponent_top hf)

theorem value_ae_pos (h : TemporalNoise.Space H) :
    ∀ᵐ ω ∂P, 0 < W h ω := by
  filter_upwards [PAM.WickCylinderProjection.value_ae D.isometry (law D) h] with ω hω
  rw [hω]
  exact Real.exp_pos _

omit [IsFiniteMeasure ν] in
theorem average_nonneg [IsProbabilityMeasure ν] (hv : StronglyMeasurable v)
    (R : ℝ) (hR : ∀ a, ‖v a‖ ≤ R) (hf : MemLp f ∞ ν) (hn : 0 ≤ᵐ[ν] f) :
    0 ≤ average D ν v f := by
  have cone : Convex ℝ (Ici (0 : Lp ℝ 2 P)) := by
    intro F hF G hG a b ha hb _
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [(Lp.coeFn_nonneg F).mpr hF, (Lp.coeFn_nonneg G).mpr hG,
      Lp.coeFn_smul a F, Lp.coeFn_smul b G, Lp.coeFn_add (a • F) (b • G)] with ω hFω hGω hF' hG' hsum
    simp only [hsum, Pi.add_apply, hF', hG', Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact add_nonneg (mul_nonneg ha hFω) (mul_nonneg hb hGω)
  refine cone.integral_mem isClosed_Ici ?_ (integrable_weighted D ν v f hv R hR hf)
  filter_upwards [hn] with a ha
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [Lp.coeFn_smul (f a) (W (v a)), value_ae_pos D (v a)] with ω he hp
  simpa only [he, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using mul_nonneg ha hp.le

theorem integral_average [CompleteSpace H] (hv : StronglyMeasurable v)
    (R : ℝ) (hR : ∀ a, ‖v a‖ ≤ R) (hf : MemLp f ∞ ν) :
    (∫ ω, average D ν v f ω ∂P) = ∫ a, f a ∂ν := by
  rw [← PAM.OrderedWienerFull.expectation_eq_integral D.indexedNoise]
  change (PAM.OrderedWienerFull.expectation D.indexedNoise) (∫ a, f a • W (v a) ∂ν) = _
  rw [← (PAM.OrderedWienerFull.expectation D.indexedNoise).integral_comp_comm
    (integrable_weighted D ν v f hv R hR hf)]
  apply integral_congr_ae
  filter_upwards with a
  rw [map_smul, PAM.OrderedWienerFull.expectation_eq_integral,
    integral_congr_ae (PAM.WickCylinderProjection.value_ae D.isometry (law D) (v a)),
    PAM.GaussianWickExponential.integral_hilbert D.isometry (law D), smul_eq_mul, mul_one]

omit [IsFiniteMeasure ν] in
theorem average_ae_nonneg [IsProbabilityMeasure ν] (hv : StronglyMeasurable v)
    (R : ℝ) (hR : ∀ a, ‖v a‖ ≤ R) (hf : MemLp f ∞ ν) (hn : 0 ≤ᵐ[ν] f) :
    0 ≤ᵐ[P] average D ν v f :=
  (Lp.coeFn_nonneg _).mpr (average_nonneg D ν v f hv R hR hf hn)

end BCCK.GivenWickAverage
