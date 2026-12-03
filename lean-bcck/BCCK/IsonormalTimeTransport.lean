module
public import BCCK.IsonormalIsometryLaw
public import BCCK.TemporalExtension
public import BCCK.TemporalReflection
public import BCCK.OriginalIntervalIndependence

/-! # Shifted and reflected original isonormal data and interval observations -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace BCCK.IsonormalTimeTransport

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω] {P : Measure Ω}
  (D : IsonormalData.Data H Ω P)

local notation "V" => TemporalNoise.Space H

/-- Apply the original W to an isometrically transported test on the same probability space. -/
def data (e : V →ₗᵢ[ℝ] V) : IsonormalData.Data H Ω P where
  W f := D.W (e f)
  measurable f := D.measurable (e f)
  gaussian := D.gaussian.comp_right e
  centered f := D.centered (e f)
  pairing f g := (D.pairing (e f) (e g)).trans (e.inner_map_map f g)
  add_ae f g := by
    rw [map_add]
    exact D.add_ae (e f) (e g)
  smul_ae c f := by
    rw [map_smul]
    exact D.smul_ae c (e f)

theorem law (e : V →ₗᵢ[ℝ] V) :
    P.map (fun ω f ↦ (data D e).W f ω) = P.map (fun ω f ↦ D.W f ω) :=
  IsonormalIsometryLaw.map_eq D e

theorem measurable_observable (A : Set ℝ) (f : V) (hf : f ∈ TemporalNoise.supported A) :
    Measurable[D.supportedSigma A] (D.W f) :=
  Measurable.of_comap_le (le_iSup_of_le (⟨f,hf⟩ : TemporalNoise.supported (H := H) A) le_rfl)

/-- Forward time-shift sends every initial-window test to its actual elapsed observation interval. -/
theorem measurable_shift (a : ℝ) (ha : 0 ≤ a) (T : ℝ) (f : V)
    (hf : f ∈ TemporalNoise.supported (Ioo 0 T)) :
    Measurable[D.supportedSigma (Ioo a (a+T))] ((data D (TemporalExtension.shift a ha)).W f) :=
  measurable_observable D _ _ (TemporalExtension.shift_supported a ha T f hf)

/-- Reflecting the original test preserves measurability with respect to the actual interval. -/
theorem measurable_reflection (s t : ℝ) (hs : 0 ≤ s) (f : V)
    (hf : f ∈ TemporalNoise.supported (Ioo s t)) :
    Measurable[D.supportedSigma (Ioo s t)] ((data D (TemporalReflection.isometry s t hs)).W f) :=
  measurable_observable D _ _ (TemporalReflection.isometry_supported s t hs f hf)

end BCCK.IsonormalTimeTransport
