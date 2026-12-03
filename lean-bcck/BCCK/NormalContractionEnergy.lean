module
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Finite-time normal contractions from genuine dominated transition marginals

On any possibly infinite spatial measure, actual square integrability and both
transition marginal bounds imply that every zero-preserving 1-Lipschitz map
decreases the actual finite-time quadratic energy. Cross integrability and
quotient compatibility are proved; no generator-domain stability is assumed.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace BCCK.NormalContractionEnergy
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (π : Measure (X × X))
  (hfst : π.map Prod.fst ≤ μ) (hsnd : π.map Prod.snd ≤ μ)

include hfst in
theorem memLp_fst {f : X → ℝ} (hf : MemLp f 2 μ) :
    MemLp (fun q : X × X ↦ f q.1) 2 π :=
  (hf.mono_measure hfst).comp_measurePreserving ⟨measurable_fst,rfl⟩

include hsnd in
theorem memLp_snd {f : X → ℝ} (hf : MemLp f 2 μ) :
    MemLp (fun q : X × X ↦ f q.2) 2 π :=
  (hf.mono_measure hsnd).comp_measurePreserving ⟨measurable_snd,rfl⟩

include hfst hsnd in
theorem integrable_cross {f : X → ℝ} (hf : MemLp f 2 μ) :
    Integrable (fun q : X × X ↦ f q.1 * f q.2) π :=
  (memLp_fst μ π hfst hf).integrable_mul (memLp_snd μ π hsnd hf)

variable (C : ℝ → ℝ) (hc : LipschitzWith 1 C) (hzero : C 0 = 0)

include hc hzero in
theorem abs_apply_le (a : ℝ) : |C a| ≤ |a| := by
  simpa only [hzero, sub_zero, Real.norm_eq_abs, NNReal.coe_one, one_mul]
    using hc.norm_sub_le a 0

include hc hzero in
theorem defect_nonneg (a : ℝ) : 0 ≤ a^2 - (C a)^2 := by
  have h := abs_apply_le C hc hzero a
  have he := (sq_le_sq₀ (abs_nonneg (C a)) (abs_nonneg a)).mpr h
  simpa only [sq_abs] using sub_nonneg.mpr he

include hc in
theorem cross_diff_le (a b : ℝ) :
    a*b - C a*C b ≤ ((a^2-(C a)^2) + (b^2-(C b)^2))/2 := by
  have h : |C a-C b| ≤ |a-b| := by
    simpa only [Real.norm_eq_abs, NNReal.coe_one, one_mul] using hc.norm_sub_le a b
  have he := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr h
  simp only [sq_abs] at he
  nlinarith

include hfst in
theorem integral_fst_le {d : X → ℝ} (hd : Integrable d μ) (hn : ∀ x, 0 ≤ d x) :
    (∫ q, d q.1 ∂π) ≤ ∫ x, d x ∂μ := by
  have hm := hd.mono_measure hfst
  rw [← integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable]
  exact integral_mono_measure hfst (Eventually.of_forall hn) hd

include hsnd in
theorem integral_snd_le {d : X → ℝ} (hd : Integrable d μ) (hn : ∀ x, 0 ≤ d x) :
    (∫ q, d q.2 ∂π) ≤ ∫ x, d x ∂μ := by
  have hm := hd.mono_measure hsnd
  rw [← integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable]
  exact integral_mono_measure hsnd (Eventually.of_forall hn) hd

def energy (f : X → ℝ) : ℝ := (∫ x, f x ^ 2 ∂μ) - ∫ q, f q.1 * f q.2 ∂π

include hfst hsnd in
theorem energy_congr {f g : X → ℝ} (he : f =ᵐ[μ] g) : energy μ π f = energy μ π g := by
  have h1 := ae_of_ae_map measurable_fst.aemeasurable
    ((Measure.absolutelyContinuous_of_le hfst).ae_eq he)
  have h2 := ae_of_ae_map measurable_snd.aemeasurable
    ((Measure.absolutelyContinuous_of_le hsnd).ae_eq he)
  apply congrArg₂ (fun a b : ℝ ↦ a-b)
  · exact integral_congr_ae (he.mono (fun _ h ↦ congrArg (fun x : ℝ ↦ x^2) h))
  · apply integral_congr_ae
    filter_upwards [h1,h2] with q hq1 hq2
    rw [hq1,hq2]

include hfst hsnd hc hzero in
theorem energy_comp_le {f : X → ℝ} (hf : MemLp f 2 μ) :
    energy μ π (C ∘ f) ≤ energy μ π f := by
  have hg : MemLp (C ∘ f) 2 μ := hc.comp_memLp hzero hf
  have hdf := (memLp_fst μ π hfst hf).integrable_sq.sub
    (memLp_fst μ π hfst hg).integrable_sq
  have hds := (memLp_snd μ π hsnd hf).integrable_sq.sub
    (memLp_snd μ π hsnd hg).integrable_sq
  have hd := hf.integrable_sq.sub hg.integrable_sq
  change Integrable (fun q : X × X ↦ f q.1 ^ 2 - (C ∘ f) q.1 ^ 2) π at hdf
  change Integrable (fun q : X × X ↦ f q.2 ^ 2 - (C ∘ f) q.2 ^ 2) π at hds
  change Integrable (fun x ↦ f x ^ 2 - (C ∘ f) x ^ 2) μ at hd
  have hcross := integral_mono
    ((integrable_cross μ π hfst hsnd hf).sub (integrable_cross μ π hfst hsnd hg))
    ((hdf.add hds).div_const 2) (fun q ↦ cross_diff_le C hc (f q.1) (f q.2))
  simp only [Pi.sub_apply, Pi.add_apply] at hcross
  rw [integral_sub (integrable_cross μ π hfst hsnd hf)
    (integrable_cross μ π hfst hsnd hg), integral_div,
    integral_add hdf hds] at hcross
  have h1 := integral_fst_le μ π hfst hd (fun x ↦ defect_nonneg C hc hzero (f x))
  have h2 := integral_snd_le μ π hsnd hd (fun x ↦ defect_nonneg C hc hzero (f x))
  rw [integral_sub hf.integrable_sq hg.integrable_sq] at h1 h2
  dsimp only [energy]
  dsimp only [Function.comp_def] at *
  linarith
end BCCK.NormalContractionEnergy
