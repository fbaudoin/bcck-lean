module
public import BCCK.IndependentProfilePairLaw
/-! # Direct independent-profile law bounds on the original sample space

The two genuine code-comap sigma algebras discharge the coarser-measurability premises of the
same-space inequality. Actual independent Borel profile codes suffice; no chosen jointly
measurable coarser version of the raw spatial field is supplied as a hypothesis.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace BCCK.IndependentProfilePairIndep
variable {X Ω S : Type*} [MeasurableSpace X] [m₀ : MeasurableSpace Ω] [MeasurableSpace S]
  (μ : Measure X) [SFinite μ] (P : Measure Ω) [IsFiniteMeasure P]

/-- The source inequality uses the actual two parameter-comap sigma algebras. -/
theorem common_profile (E : X × S → ℝ≥0∞) (hE : Measurable E)
    (u v : Ω → S) (hu : Measurable u) (hv : Measurable v)
    (hi : IndepFun u v P) (hLaw : IdentDistrib u v P P)
    (p : ℝ) (hp : 1 ≤ p) (hμ : μ univ ≠ 0) (hμfin : μ univ ≠ ∞)
    (hfin : (∫⁻ ω, (IndependentProfilePair.mass μ (fun z : X × Ω ↦ E (z.1,u z.2)) ω)^p ∂P) ≠ ∞) :
    (μ univ)⁻¹ * (∫⁻ ω, (IndependentProfilePair.mass μ
      (fun z : X × Ω ↦ E (z.1,u z.2)) ω)^p ∂P)^(2/p) ≤
      (∫⁻ ω, (∫⁻ x, E (x,u ω)*E (x,v ω) ∂μ)^p ∂P)^(1/p) := by
  let m₁ : MeasurableSpace Ω := MeasurableSpace.comap u inferInstance
  let m₂ : MeasurableSpace Ω := MeasurableSpace.comap v inferInstance
  have h₁ : m₁ ≤ m₀ := hu.comap_le
  have h₂ : m₂ ≤ m₀ := hv.comap_le
  have hU : @Measurable Ω S m₁ _ u := Measurable.of_comap_le le_rfl
  have hV : @Measurable Ω S m₂ _ v := Measurable.of_comap_le le_rfl
  exact @IndependentProfilePairSigma.norm_lower_of_law X Ω _ m₀ μ _ P _
    m₁ m₂ h₁ h₂ hi S _ E hE
    u v hU hV hLaw p hp hμ hμfin hfin

variable [MeasurableSpace.CountablyGenerated X]
local instance : MeasurableSpace (KernelProfileDecoder.Code μ) := borel _
local instance : BorelSpace (KernelProfileDecoder.Code μ) := ⟨rfl⟩

/-- Actual independence and identical law of Borel codes suffice on SAME Ω/P. -/
theorem code_law (f g : X × Ω → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hi : IndepFun (KernelProfileLaw.profile μ f hf) (KernelProfileLaw.profile μ g hg) P)
    (hLaw : IdentDistrib (KernelProfileLaw.profile μ f hf) (KernelProfileLaw.profile μ g hg) P P)
    (p : ℝ) (hp : 1 ≤ p) (hμ : μ univ ≠ 0) (hμfin : μ univ ≠ ∞)
    (hfin : (∫⁻ ω, (∫⁻ x, ENNReal.ofReal (f (x,ω)) ∂μ)^p ∂P) ≠ ∞) :
    (μ univ)⁻¹ * (∫⁻ ω, (∫⁻ x, ENNReal.ofReal (f (x,ω)) ∂μ)^p ∂P)^(2/p) ≤
      (∫⁻ ω, (∫⁻ x, ENNReal.ofReal (f (x,ω))*ENNReal.ofReal (g (x,ω)) ∂μ)^p ∂P)^(1/p) := by
  let u := KernelProfileLaw.profile μ f hf
  let v := KernelProfileLaw.profile μ g hg
  have hu : Measurable u := (KernelProfileLaw.stronglyMeasurable_profile μ f hf).measurable
  have hv : Measurable v := (KernelProfileLaw.stronglyMeasurable_profile μ g hg).measurable
  have hm (ω : Ω) :
      IndependentProfilePair.mass μ (fun z : X × Ω ↦ KernelProfileDecoder.decode μ (z.1,u z.2)) ω =
        ∫⁻ x, ENNReal.ofReal (f (x,ω)) ∂μ :=
    lintegral_congr_ae (KernelProfileDecoder.decode_profile_ae μ f hf ω)
  have hpair (ω : Ω) :
      (∫⁻ x, KernelProfileDecoder.decode μ (x,u ω)*KernelProfileDecoder.decode μ (x,v ω) ∂μ) =
        ∫⁻ x, ENNReal.ofReal (f (x,ω))*ENNReal.ofReal (g (x,ω)) ∂μ :=
    lintegral_congr_ae ((KernelProfileDecoder.decode_profile_ae μ f hf ω).mul
      (KernelProfileDecoder.decode_profile_ae μ g hg ω))
  have hfin' : (∫⁻ ω, (IndependentProfilePair.mass μ
      (fun z : X × Ω ↦ KernelProfileDecoder.decode μ (z.1,u z.2)) ω)^p ∂P) ≠ ∞ := by
    simpa only [hm] using hfin
  have h := common_profile μ P (KernelProfileDecoder.decode μ)
    (KernelProfileDecoder.measurable_decode μ) u v hu hv hi hLaw p hp hμ hμfin hfin'
  simpa only [hm,hpair] using h
end BCCK.IndependentProfilePairIndep
