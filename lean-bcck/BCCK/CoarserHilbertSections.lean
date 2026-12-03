module

public import BCCK.CoarserScalarIntegral
public import BCCK.CoarserStrongMeasurability
public import PAM.L2Pairing
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Coarser measurability of Hilbert fields from actual scalar spatial sections

Scalarization uses an actual spatial L² isometry and actual representative
pairings. No point evaluation on the Hilbert space, ambient separability, or
coarser joint-product measurability is assumed.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

namespace BCCK.CoarserHilbertSections

variable {X Ω H : Type*} [MeasurableSpace X] [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (μ : Measure X) [SigmaFinite μ] (P : Measure Ω) [IsFiniteMeasure P]
  (J : H →ₗᵢ[ℝ] Lp ℝ 2 μ)

/-- Actual original L² representatives with coarser measurable scalar sections
determine coarser strong measurability of the original Hilbert field. -/
theorem aestronglyMeasurable (g : Ω → H) (hg : MemLp g 2 P)
    (F : Ω × X → ℝ) (hF : Measurable F)
    (hsections : ∀ᵐ ω ∂P, (fun x ↦ F (ω, x)) =ᵐ[μ] (J (g ω) : X → ℝ))
    (σ : MeasurableSpace Ω) (hσ : σ ≤ mΩ)
    (ha : ∀ᵐ x ∂μ, AEStronglyMeasurable[σ] (fun ω ↦ F (ω, x)) P) :
    AEStronglyMeasurable[σ] g P := by
  let : MeasurableSpace Ω := mΩ
  apply CoarserStrongMeasurability.of_dual g (hg.integrable (by norm_num)) σ hσ
  intro c
  let v : H := (InnerProductSpace.toDual ℝ H).symm c
  let f : X × Ω → ℝ := fun q ↦ J v q.1 * F (q.2, q.1)
  have hf : Measurable f :=
    ((Lp.stronglyMeasurable (J v)).measurable.comp measurable_fst).mul
      (hF.comp measurable_swap)
  have hfa : ∀ᵐ x ∂μ, AEStronglyMeasurable[σ] (fun ω ↦ f (x, ω)) P := by
    filter_upwards [ha] with x hx
    simpa only [f, Pi.mul_apply, id_eq] using
      ((continuous_const : Continuous (fun _ : ℝ ↦ J v x)).mul continuous_id).comp_aestronglyMeasurable hx
  have hfi : ∀ᵐ ω ∂P, Integrable (fun x ↦ f (x, ω)) μ := by
    filter_upwards [hsections] with ω hω
    apply (PAM.L2Pairing.integrable_mul (J v) (J (g ω))).congr
    filter_upwards [hω] with x hx
    change J v x * J (g ω) x = J v x * F (ω, x)
    rw [hx]
  have hm := CoarserScalarIntegral.aestronglyMeasurable μ P f hf σ hσ hfa hfi
  have he : (fun ω ↦ c (g ω)) =ᵐ[P] (fun ω ↦ ∫ x, f (x, ω) ∂μ) := by
    filter_upwards [hsections] with ω hω
    calc
      _ = inner ℝ v (g ω) := (InnerProductSpace.toDual_symm_apply).symm
      _ = inner ℝ (J v) (J (g ω)) := (J.inner_map_map _ _).symm
      _ = ∫ x, J v x * J (g ω) x ∂μ := PAM.L2Pairing.inner_eq_integral_mul _ _
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hω] with x hx
        change J v x * J (g ω) x = J v x * F (ω, x)
        rw [hx]
  exact hm.congr he.symm

end BCCK.CoarserHilbertSections
