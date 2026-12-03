module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Dominated convergence of actual pathwise energy moments -/

@[expose] public section
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace BCCK.SampleBracketLimit
variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  (P : Measure Ω) [SFinite P] (ν : Measure T) [SFinite ν]

/-- Dominated convergence on the original product first passes to almost every
time integral, then to its real nonnegative power on the sample space. -/
theorem tendsto_bracket_moment (q : ℝ) (hq : 0 ≤ q)
    (F : ℕ → Ω × T → ℝ) (f g : Ω × T → ℝ)
    (hF : ∀ n, AEStronglyMeasurable (F n) (P.prod ν))
    (hf : AEStronglyMeasurable f (P.prod ν))
    (hg : Integrable g (P.prod ν))
    (hFdom : ∀ n, ∀ᵐ z ∂P.prod ν, 0 ≤ F n z ∧ F n z ≤ g z)
    (hfd : ∀ᵐ z ∂P.prod ν, 0 ≤ f z ∧ f z ≤ g z)
    (hl : ∀ᵐ z ∂P.prod ν, Tendsto (fun n ↦ F n z) atTop (𝓝 (f z)))
    (hgi : Integrable (fun ω ↦ (∫ s, g (ω,s) ∂ν)^q) P) :
    (∀ n, Integrable (fun ω ↦ (∫ s, F n (ω,s) ∂ν)^q) P) ∧
      Integrable (fun ω ↦ (∫ s, f (ω,s) ∂ν)^q) P ∧
      Tendsto (fun n ↦ ∫ ω, (∫ s, F n (ω,s) ∂ν)^q ∂P) atTop
        (𝓝 (∫ ω, (∫ s, f (ω,s) ∂ν)^q ∂P)) := by
  let G (ω : Ω) := ∫ s, g (ω,s) ∂ν
  let B (n : ℕ) (ω : Ω) := ∫ s, F n (ω,s) ∂ν
  let b (ω : Ω) := ∫ s, f (ω,s) ∂ν
  have hFR : ∀ᵐ ω ∂P, ∀ n, AEStronglyMeasurable (fun s ↦ F n (ω,s)) ν :=
    ae_all_iff.mpr (fun n ↦ (hF n).prodMk_left)
  have hdR : ∀ᵐ ω ∂P, ∀ n, ∀ᵐ s ∂ν, 0 ≤ F n (ω,s) ∧ F n (ω,s) ≤ g (ω,s) :=
    ae_all_iff.mpr (fun n ↦ Measure.ae_ae_of_ae_prod (hFdom n))
  have hgen : ∀ᵐ ω ∂P, Integrable (fun s ↦ g (ω,s)) ν ∧
      (∀ n, 0 ≤ B n ω ∧ B n ω ≤ G ω) ∧
      (0 ≤ b ω ∧ b ω ≤ G ω) ∧ Tendsto (fun n ↦ B n ω) atTop (𝓝 (b ω)) := by
    filter_upwards [hg.prod_right_ae,hFR,hdR,
      hf.prodMk_left,Measure.ae_ae_of_ae_prod hfd,Measure.ae_ae_of_ae_prod hl] with ω hG hM hD hm hd hlim
    have hNorm (n : ℕ) : ∀ᵐ s ∂ν, ‖F n (ω,s)‖ ≤ g (ω,s) := by
      filter_upwards [hD n] with s hs
      exact (Real.norm_of_nonneg hs.1).trans_le hs.2
    have hfi : Integrable (fun s ↦ f (ω,s)) ν := hG.mono' hm (hd.mono (fun s hs ↦
      (Real.norm_of_nonneg hs.1).trans_le hs.2))
    refine ⟨hG,?_,?_,tendsto_integral_of_dominated_convergence _ hM hG hNorm hlim⟩
    · intro n
      have hi : Integrable (fun s ↦ F n (ω,s)) ν := hG.mono' (hM n) (hNorm n)
      exact ⟨integral_nonneg_of_ae ((hD n).mono (fun _ h ↦ h.1)),
        integral_mono_ae hi hG ((hD n).mono (fun _ h ↦ h.2))⟩
    · exact ⟨integral_nonneg_of_ae (hd.mono (fun _ h ↦ h.1)),
        integral_mono_ae hfi hG (hd.mono (fun _ h ↦ h.2))⟩
  have hBm (n : ℕ) : AEStronglyMeasurable (fun ω ↦ (B n ω)^q) P :=
    ((hF n).integral_prod_right'.aemeasurable.pow_const q).aestronglyMeasurable
  have hbm : AEStronglyMeasurable (fun ω ↦ (b ω)^q) P :=
    (hf.integral_prod_right'.aemeasurable.pow_const q).aestronglyMeasurable
  have hdom (n : ℕ) : ∀ᵐ ω ∂P, ‖B n ω ^ q‖ ≤ G ω ^ q := by
    filter_upwards [hgen] with ω hω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hω.2.1 n).1 q)]
    exact Real.rpow_le_rpow (hω.2.1 n).1 (hω.2.1 n).2 hq
  have hbdom : ∀ᵐ ω ∂P, ‖b ω ^ q‖ ≤ G ω ^ q := by
    filter_upwards [hgen] with ω hω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hω.2.2.1.1 q)]
    exact Real.rpow_le_rpow hω.2.2.1.1 hω.2.2.1.2 hq
  have hc : Continuous (fun y : ℝ ↦ y^q) := continuous_id.rpow_const (fun _ ↦ Or.inr hq)
  have ht : ∀ᵐ ω ∂P, Tendsto (fun n ↦ B n ω ^ q) atTop (𝓝 (b ω ^ q)) := by
    filter_upwards [hgen] with ω hω
    exact hc.continuousAt.tendsto.comp hω.2.2.2
  exact ⟨fun n ↦ hgi.mono' (hBm n) (hdom n), hgi.mono' hbm hbdom,
    tendsto_integral_of_dominated_convergence _ hBm hgi hdom ht⟩

end BCCK.SampleBracketLimit
