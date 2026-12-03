module
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # One subsequence for two actual L² limits with prescribed representatives -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace BCCK.JointLpSubsequence

variable {A B E F : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [NormedAddCommGroup E] [NormedAddCommGroup F] (μ : Measure A) (ν : Measure B)

/-- A single subsequence realizes both actual L² limits almost everywhere
on their respective original spaces, with every prescribed representative. -/
theorem exists_ae_tendsto_both (x : ℕ → Lp E 2 μ) (x₀ : Lp E 2 μ)
    (y : ℕ → Lp F 2 ν) (y₀ : Lp F 2 ν)
    (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀))
    (X : ℕ → A → E) (X₀ : A → E) (Y : ℕ → B → F) (Y₀ : B → F)
    (hX : ∀ n, x n =ᵐ[μ] X n) (hX₀ : x₀ =ᵐ[μ] X₀)
    (hY : ∀ n, y n =ᵐ[ν] Y n) (hY₀ : y₀ =ᵐ[ν] Y₀) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      (∀ᵐ a ∂μ, Tendsto (fun n ↦ X (k n) a) atTop (𝓝 (X₀ a))) ∧
      (∀ᵐ b ∂ν, Tendsto (fun n ↦ Y (k n) b) atTop (𝓝 (Y₀ b))) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨a,ha,hax⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  obtain ⟨b,hb,hby⟩ := (tendstoInMeasure_of_tendsto_Lp (hy.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨a ∘ b, ha.comp hb, ?_, ?_⟩
  · filter_upwards [hax, hX₀, ae_all_iff.mpr hX] with z hz hz₀ hze
    have hcomp : Tendsto (fun n ↦ x (a (b n)) z) atTop (𝓝 (x₀ z)) :=
      hz.comp hb.tendsto_atTop
    simpa only [Function.comp_apply,hze,hz₀] using hcomp
  · filter_upwards [hby, hY₀, ae_all_iff.mpr hY] with z hz hz₀ hze
    simpa only [Function.comp_apply,hze,hz₀] using hz

end BCCK.JointLpSubsequence
