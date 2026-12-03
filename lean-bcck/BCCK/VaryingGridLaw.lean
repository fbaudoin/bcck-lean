module
public import BCCK.DiscreteMarkovGrid

/-! # Adjacent pair laws for a Markov trajectory with varying transitions -/

@[expose] public section
open Function MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 600000

namespace BCCK.VaryingGridLaw
open DiscreteMarkovGrid (Prefix last measurable_last step)

variable {Y : Type*} [MeasurableSpace Y]

/-- Start with a probability law and use the specified kernel at each index. -/
def law (M₀ : Measure Y) (A : ℕ → Kernel Y Y) [∀ n, IsMarkovKernel (A n)] :
    Measure (ℕ → Y) :=
  Kernel.trajMeasure (X := fun _ ↦ Y) M₀ (fun n ↦ step (A n) n)

instance law_probability (M₀ : Measure Y) [IsProbabilityMeasure M₀]
    (A : ℕ → Kernel Y Y) [∀ n, IsMarkovKernel (A n)] :
    IsProbabilityMeasure (law M₀ A) := by
  unfold law
  infer_instance

theorem map_eval_zero (M₀ : Measure Y) [IsProbabilityMeasure M₀]
    (A : ℕ → Kernel Y Y) [∀ n, IsMarkovKernel (A n)] :
    (law M₀ A).map (fun a : ℕ → Y ↦ a 0) = M₀ := by
  let e : Prefix Y 0 ≃ᵐ Y := MeasurableEquiv.piUnique _
  have he : last (X := Y) 0 = e := rfl
  have hprefix : (law M₀ A).map (frestrictLe (π := fun _ ↦ Y) 0) = M₀.map e.symm := by
    unfold law Kernel.trajMeasure
    rw [Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self, Measure.id_comp]
  change (law M₀ A).map (last 0 ∘ frestrictLe 0) = M₀
  rw [← Measure.map_map (measurable_last 0) (measurable_frestrictLe 0),
    hprefix, Measure.map_map (measurable_last 0) e.symm.measurable, he]
  simp

/-- The true adjacent-pair law is the old marginal composed with the next transition. -/
theorem map_eval_pair (M₀ : Measure Y) [IsProbabilityMeasure M₀]
    (A : ℕ → Kernel Y Y) [∀ n, IsMarkovKernel (A n)] (n : ℕ) :
    (law M₀ A).map (fun a : ℕ → Y ↦ (a n, a (n+1))) =
      ((law M₀ A).map (fun a : ℕ → Y ↦ a n)) ⊗ₘ A n := by
  let μ := law M₀ A
  let ν := μ.map (frestrictLe (π := fun _ ↦ Y) n)
  let g : Prefix Y n × Y → Y × Y := fun z ↦ (last n z.1, z.2)
  have hg : Measurable g := ((measurable_last n).comp measurable_fst).prodMk measurable_snd
  let v : (ℕ → Y) → Prefix Y n × Y := fun a ↦ (frestrictLe n a, a (n+1))
  have hv : Measurable v := (measurable_frestrictLe n).prodMk (measurable_pi_apply (n+1))
  have hpair : ν ⊗ₘ step (A n) n = μ.map v :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ ↦ Y) (μ₀ := M₀) (κ := fun k ↦ step (A k) k) (a := n)
  change μ.map (g ∘ v) = _
  rw [← Measure.map_map hg hv, ← hpair]
  have hcoord : μ.map (fun a : ℕ → Y ↦ a n) = ν.map (last n) := by
    change μ.map (last n ∘ frestrictLe n) = _
    rw [← Measure.map_map (measurable_last n) (measurable_frestrictLe n)]
  change (ν ⊗ₘ step (A n) n).map g = μ.map (fun (a : ℕ → Y) ↦ a n) ⊗ₘ A n
  rw [hcoord]
  apply Measure.ext_of_lintegral
  intro f hf
  have hfg : Measurable (fun z ↦ f (g z)) := hf.comp hg
  rw [lintegral_map hf hg, Measure.lintegral_compProd hfg, Measure.lintegral_compProd hf]
  have hin : Measurable (fun x ↦ ∫⁻ y, f (x,y) ∂A n x) :=
    hf.lintegral_kernel_prod_right'
  rw [lintegral_map hin (measurable_last n)]
  rfl

end BCCK.VaryingGridLaw
