module
public import BCCK.IsonormalIsometryLaw
public import BCCK.GivenWickAverage

/-! # Joint original Wick-exponential laws under a time Hilbert isometry -/

@[expose] public section
open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace BCCK.IsonormalWickIsometryLaw

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω] {P : Measure Ω}
  (D : IsonormalData.Data H Ω P)

local notation "T" => TemporalNoise.Space H
local notation "W" => PAM.WickCylinderProjection.value D.isometry (GivenWickAverage.law D)

theorem value_ae (v : T) :
    (W v : Ω → ℝ) =ᵐ[P] fun ω ↦ Real.exp (D.W v ω - ‖v‖^2/2) := by
  filter_upwards [PAM.WickCylinderProjection.value_ae D.isometry (GivenWickAverage.law D) v,
    D.noise_ae v] with ω h hv
  change D.noise v ω = D.W v ω at hv
  rw [h,PAM.GaussianWickExponential.hilbert]
  congr 2

/-- Countable joint laws of the original Wick exponentials are invariant. -/
theorem joint {I : Type*} [Countable I] (e : T →ₗᵢ[ℝ] T) (v : I → T) :
    IdentDistrib (fun ω i ↦ W (e (v i)) ω) (fun ω i ↦ W (v i) ω) P P := by
  let F := fun z : I → ℝ ↦ fun i ↦ Real.exp (z i - ‖v i‖^2/2)
  have hF : Measurable F := by
    apply Measurable.of_eval
    intro i
    exact ((measurable_pi_apply i).sub measurable_const).exp
  let X := fun ω i ↦ D.W (e (v i)) ω
  let Y := fun ω i ↦ D.W (v i) ω
  have h := (IsonormalIsometryLaw.joint D e v).comp hF
  have hx : (fun ω i ↦ W (e (v i)) ω) =ᵐ[P] F ∘ X := by
    filter_upwards [ae_all_iff.mpr (fun i ↦ value_ae D (e (v i)))] with ω hω
    funext i
    exact (hω i).trans (by rw [e.norm_map]; rfl)
  have hy : (fun ω i ↦ W (v i) ω) =ᵐ[P] F ∘ Y := by
    filter_upwards [ae_all_iff.mpr (fun i ↦ value_ae D (v i))] with ω hω
    exact funext hω
  exact (IdentDistrib.of_ae_eq h.aemeasurable_fst hx.symm).symm.trans
    (h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd hy.symm))

end BCCK.IsonormalWickIsometryLaw
