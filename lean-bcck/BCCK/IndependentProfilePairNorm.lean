module
public import BCCK.IndependentProfilePairIndep
/-! # The independent-pair bound in the source Lp norm normalization

The two genuine code-comap sigma algebras discharge the coarser-measurability premises of the
same-space inequality. Actual independent Borel profile codes suffice; no chosen jointly
measurable coarser version of the raw spatial field is supplied as a hypothesis.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace BCCK.IndependentProfilePairNorm
variable {X Ω S : Type*} [MeasurableSpace X] [m₀ : MeasurableSpace Ω] [MeasurableSpace S]
  (μ : Measure X) [SFinite μ] (P : Measure Ω) [IsFiniteMeasure P]

variable [MeasurableSpace.CountablyGenerated X]
local instance : MeasurableSpace (KernelProfileDecoder.Code μ) := borel _
local instance : BorelSpace (KernelProfileDecoder.Code μ) := ⟨rfl⟩

/-- Independent and identically distributed codes give the source norm bound for the
literal random spatial integrals, including infinite overlap and real order one. -/
theorem lower (f g : X × Ω → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hi : IndepFun (KernelProfileLaw.profile μ f hf) (KernelProfileLaw.profile μ g hg) P)
    (hLaw : IdentDistrib (KernelProfileLaw.profile μ f hf) (KernelProfileLaw.profile μ g hg) P P)
    (q : ℝ) (hq : 1 ≤ q) (hμ : μ univ ≠ 0) (hμfin : μ univ ≠ ∞)
    (hM : MemLp (fun ω ↦ ∫⁻ x, ENNReal.ofReal (f (x,ω)) ∂μ) (ENNReal.ofReal q) P) :
    (μ univ)⁻¹ * (eLpNorm (fun ω ↦ ∫⁻ x, ENNReal.ofReal (f (x,ω)) ∂μ) (ENNReal.ofReal q) P)^2 ≤
      eLpNorm (fun ω ↦ ∫⁻ x, ENNReal.ofReal (f (x,ω))*ENNReal.ofReal (g (x,ω)) ∂μ)
        (ENNReal.ofReal q) P := by
  have hm : AEStronglyMeasurable (fun ω ↦ ∫⁻ x, ENNReal.ofReal (f (x,ω)) ∂μ) P :=
    (show Measurable (Function.uncurry (fun x ω ↦ ENNReal.ofReal (f (x,ω))))
      from hf.ennreal_ofReal).lintegral_prod_left.aestronglyMeasurable
  have hfg : AEStronglyMeasurable
      (fun ω ↦ ∫⁻ x, ENNReal.ofReal (f (x,ω))*ENNReal.ofReal (g (x,ω)) ∂μ) P :=
    (show Measurable (Function.uncurry
      (fun x ω ↦ ENNReal.ofReal (f (x,ω))*ENNReal.ofReal (g (x,ω))))
      from hf.ennreal_ofReal.mul hg.ennreal_ofReal).lintegral_prod_left.aestronglyMeasurable
  have hq₀ := zero_lt_one.trans_le hq
  have hq₁ := (ENNReal.ofReal_pos.mpr hq₀).ne'
  have hq₂ : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have hpow := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hq₁ hq₂ hm).mp hM
  have hv := IndependentProfilePairIndep.code_law μ P f g hf hg hi hLaw q hq hμ hμfin
    (by simpa only [ENNReal.toReal_ofReal hq₀.le,enorm_eq_self] using hpow.ne)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := P) hq₁ hq₂ hm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := P) hq₁ hq₂ hfg]
  simp only [enorm_eq_self,ENNReal.toReal_ofReal hq₀.le]
  rw [← ENNReal.rpow_two,← ENNReal.rpow_mul,show (1/q)*2=2/q by ring]
  exact hv
end BCCK.IndependentProfilePairNorm
