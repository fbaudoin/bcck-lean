module
public import BCCK.GivenAdaptedBDG
public import BCCK.GivenScalarIntegral
public import BCCK.GivenWhiteScalarIntegral

/-! # The source scalar BDG inequality with the literal colored and white brackets

Both estimates use the genuine previously constructed integral on the original
probability space. Their pathwise brackets are respectively the original
signed covariance double integral and the original spatial square integral.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace BCCK.OriginalScalarBDG

/-- An actual product-a.e. equality gives equality of pathwise integrals on the same sample space. -/
theorem path_integral_ae {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (ν : Measure A) [SFinite ν] (P : Measure Ω) [SFinite P]
    (f g : A × Ω → ℝ) (h : f =ᵐ[ν.prod P] g) :
    (fun ω ↦ ∫ t, f (t,ω) ∂ν) =ᵐ[P] (fun ω ↦ ∫ t, g (t,ω) ∂ν) := by
  have hs : MeasurePreserving (Prod.swap : Ω × A → A × Ω) (P.prod ν) (ν.prod P) :=
    Measure.measurePreserving_swap
  filter_upwards [Measure.ae_ae_of_ae_prod (hs.quasiMeasurePreserving.ae_eq_comp h)] with ω hω
  exact integral_congr_ae hω

namespace Colored
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (AdmissibleJointFields.Hilbert μ hK) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (AdmissibleJointFields.Hilbert μ hK)))
  (T : ℝ≥0) (Φ : (ℝ × Ω) × X → ℝ)
  (hphysical : MemLp (AdmissibleJointFields.physical μ (K := K) Φ) 2
    (((GivenScalarIntegral.timeMeasure T).prod P).prod μ))
  (hΦ : Measurable Φ)
  (hadm : ∀ᵐ q ∂(GivenScalarIntegral.timeMeasure T).prod P,
    AdmissibleTests.Admissible μ K (fun x ↦ Φ (q,x)))
  (ha : ∀ᵐ r ∂GivenScalarIntegral.timeMeasure T, ∀ᵐ x ∂μ,
    AEStronglyMeasurable[D.filtration r.toNNReal] (fun ω ↦ Φ ((r,ω),x)) P)
local notation "U" => GivenScalarIntegral.raw μ hK D T Φ hphysical
local notation "V" => GivenScalarIntegral.process μ hK D basis T Φ hphysical hΦ hadm ha T
local notation "C" => GivenGridBracket.constant

/-- The literal original signed covariance bracket at the given horizon. -/
def bracket (T : ℝ≥0) (Φ : (ℝ × Ω) × X → ℝ) (ω : Ω) : ℝ :=
  ∫ t in Ioc (0 : ℝ) (T : ℝ), ∫ y, ∫ z,
    Φ ((t,ω),y) * Φ ((t,ω),z) * (AdmissibleTests.covariance μ K y z).toReal ∂μ ∂μ

include hadm in
omit [P.IsComplete] in
/-- The original Hilbert pathwise bracket and the literal signed covariance agree almost surely. -/
theorem bracket_ae : GivenAdaptedBDG.bracket U T =ᵐ[P] bracket (K := K) μ T Φ := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  refine path_integral_ae (GivenScalarIntegral.timeMeasure T) P
    (fun q ↦ ‖U q.1.toNNReal q.2‖^2)
    (fun q ↦ ∫ y, ∫ z, Φ (q,y)*Φ (q,z)*(AdmissibleTests.covariance μ K y z).toReal ∂μ ∂μ) ?_
  filter_upwards [GivenScalarIntegral.raw_ae μ hK D T Φ hphysical,
    GivenScalarIntegral.field_sections μ hK D T Φ hphysical hadm] with q hraw hclass
  obtain ⟨hq,he⟩ := hclass
  rw [hraw, ← real_inner_self_eq_norm_sq, he, SobolevCompletion.inner_embed]
  exact CovariancePairing.inner_transform μ hK ⟨fun y => Φ (q,y), hq⟩ ⟨fun y => Φ (q,y), hq⟩

/-- The original colored scalar BDG estimate with the actual singular covariance. -/
theorem lintegral_le (p : ℝ) (hp : 2 ≤ p) :
    (∫⁻ ω, ENNReal.ofReal (|V ω|^p) ∂P) ≤ ENNReal.ofReal (C p) *
      ∫⁻ ω, ENNReal.ofReal ((bracket (K := K) μ T Φ ω)^(p/2)) ∂P := by
  have h := GivenAdaptedBDG.lintegral_le D basis U T
    (GivenScalarIntegral.stronglyMeasurable_raw μ hK D T Φ hphysical)
    (GivenScalarIntegral.adapted_raw μ hK D T Φ hphysical hΦ hadm ha)
    (GivenScalarIntegral.memLp_raw μ hK D T Φ hphysical) p hp
  have he := (bracket_ae μ hK D T Φ hphysical hadm).fun_comp
    (fun x : ℝ ↦ ENNReal.ofReal (x^(p/2)))
  exact h.trans_eq (congrArg (fun y ↦ ENNReal.ofReal (C p)*y) (lintegral_congr_ae he))

/-- A finite literal pathwise bracket moment gives a genuine absolute moment and its estimate. -/
theorem moment_le (p : ℝ) (hp : 2 ≤ p)
    (hb : Integrable (fun ω ↦ (bracket (K := K) μ T Φ ω)^(p/2)) P) :
    Integrable (fun ω ↦ |V ω|^p) P ∧
      (∫ ω, |V ω|^p ∂P) ≤ C p * ∫ ω, (bracket (K := K) μ T Φ ω)^(p/2) ∂P := by
  have he : (fun ω ↦ (GivenAdaptedBDG.bracket U T ω)^(p/2)) =ᵐ[P]
      (fun ω ↦ (bracket (K := K) μ T Φ ω)^(p/2)) :=
    (bracket_ae μ hK D T Φ hphysical hadm).fun_comp (fun x : ℝ ↦ x^(p/2))
  have h := GivenAdaptedBDG.moment_le D basis U T
    (GivenScalarIntegral.stronglyMeasurable_raw μ hK D T Φ hphysical)
    (GivenScalarIntegral.adapted_raw μ hK D T Φ hphysical hΦ hadm ha)
    (GivenScalarIntegral.memLp_raw μ hK D T Φ hphysical) p hp (hb.congr he.symm)
  exact ⟨h.1,h.2.trans_eq (congrArg (fun y ↦ C p*y) (integral_congr_ae he))⟩

end Colored

namespace White
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))
  (T : ℝ≥0) (Φ : (ℝ × Ω) × X → ℝ)
  (hLp : MemLp Φ 2 (((GivenWhiteScalarIntegral.timeMeasure T).prod P).prod μ))
  (hΦ : Measurable Φ)
  (ha : ∀ᵐ r ∂GivenWhiteScalarIntegral.timeMeasure T, ∀ᵐ x ∂μ,
    AEStronglyMeasurable[D.filtration r.toNNReal] (fun ω ↦ Φ ((r,ω),x)) P)
local notation "U" => GivenWhiteScalarIntegral.raw μ D T Φ hLp
local notation "V" => GivenWhiteScalarIntegral.process μ D basis T Φ hLp hΦ ha T
local notation "C" => GivenGridBracket.constant

/-- The literal white bracket uses the original spatial square. -/
def bracket (T : ℝ≥0) (Φ : (ℝ × Ω) × X → ℝ) (ω : Ω) : ℝ :=
  ∫ t in Ioc (0 : ℝ) (T : ℝ), ∫ x, Φ ((t,ω),x)^2 ∂μ

omit [P.IsComplete] in
/-- Actual equivalence of the original white Hilbert and scalar pathwise brackets. -/
theorem bracket_ae : GivenAdaptedBDG.bracket U T =ᵐ[P] bracket μ T Φ := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  refine path_integral_ae (GivenWhiteScalarIntegral.timeMeasure T) P
    (fun q ↦ ‖U q.1.toNNReal q.2‖^2) (fun q ↦ ∫ x, Φ (q,x)^2 ∂μ) ?_
  filter_upwards [GivenWhiteScalarIntegral.raw_ae μ D T Φ hLp,
    GivenWhiteScalarIntegral.field_sections μ D T Φ hLp] with q hraw hs
  rw [hraw, ← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  rw [hx,pow_two]

/-- The original white scalar BDG inequality with the original space-time square bracket. -/
theorem lintegral_le (p : ℝ) (hp : 2 ≤ p) :
    (∫⁻ ω, ENNReal.ofReal (|V ω|^p) ∂P) ≤ ENNReal.ofReal (C p) *
      ∫⁻ ω, ENNReal.ofReal ((bracket μ T Φ ω)^(p/2)) ∂P := by
  have h := GivenAdaptedBDG.lintegral_le D basis U T
    (GivenWhiteScalarIntegral.stronglyMeasurable_raw μ D T Φ hLp)
    (GivenWhiteScalarIntegral.adapted_raw μ D T Φ hLp hΦ ha)
    (GivenWhiteScalarIntegral.memLp_raw μ D T Φ hLp) p hp
  have he := (bracket_ae μ D T Φ hLp).fun_comp
    (fun x : ℝ ↦ ENNReal.ofReal (x^(p/2)))
  exact h.trans_eq (congrArg (fun y ↦ ENNReal.ofReal (C p)*y) (lintegral_congr_ae he))

/-- A finite literal pathwise bracket moment gives a genuine absolute moment and its estimate. -/
theorem moment_le (p : ℝ) (hp : 2 ≤ p)
    (hb : Integrable (fun ω ↦ (bracket μ T Φ ω)^(p/2)) P) :
    Integrable (fun ω ↦ |V ω|^p) P ∧
      (∫ ω, |V ω|^p ∂P) ≤ C p * ∫ ω, (bracket μ T Φ ω)^(p/2) ∂P := by
  have he : (fun ω ↦ (GivenAdaptedBDG.bracket U T ω)^(p/2)) =ᵐ[P]
      (fun ω ↦ (bracket μ T Φ ω)^(p/2)) :=
    (bracket_ae μ D T Φ hLp).fun_comp (fun x : ℝ ↦ x^(p/2))
  have h := GivenAdaptedBDG.moment_le D basis U T
    (GivenWhiteScalarIntegral.stronglyMeasurable_raw μ D T Φ hLp)
    (GivenWhiteScalarIntegral.adapted_raw μ D T Φ hLp hΦ ha)
    (GivenWhiteScalarIntegral.memLp_raw μ D T Φ hLp) p hp (hb.congr he.symm)
  exact ⟨h.1,h.2.trans_eq (congrArg (fun y ↦ C p*y) (integral_congr_ae he))⟩

end White
end BCCK.OriginalScalarBDG
