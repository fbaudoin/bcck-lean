module

public import PAM.WienerSquarefreeBridge
public import PAM.LpLimitBound

/-!
# Sharp hypercontractivity on the actual constructed chaos span

The finite estimate uses the proved joint covariance representation and the whole squarefree
polynomial. Actual L2 approximation and lower semicontinuity pass the exact constant to the span.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Classical NNReal ENNReal Topology MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace PAM.WienerHypercontractivity

/-- Actual laws preserve extended seminorms of measurable observables. -/
theorem eLpNorm_comp_hasLaw {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {X : A → B} (hX : HasLaw X ν μ)
    {F : B → ℝ} (hF : AEStronglyMeasurable F ν) (p : ℝ≥0∞) :
    eLpNorm (F ∘ X) p μ = eLpNorm F p ν := by
  have h := eLpNorm_map_measure (p := p) (hX.map_eq.symm ▸ hF) hX.aemeasurable
  simpa only [hX.map_eq] using h.symm

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The sharp estimate holds on every actual finite signed chronological presentation. -/
theorem eLpNorm_damping_presentation_le (p : ℝ) (hp : 2 ≤ p) (r : ℝ≥0)
    (hc : (p - 1) * Real.exp (-(r : ℝ)) ^ 2 ≤ 1)
    (f : WienerMehlerCompletion.Index V →₀ ℝ) :
    eLpNorm (WienerDamping.damping G N r (WienerMehlerCompletion.presentation N f))
        (ENNReal.ofReal p) μ ≤ eLpNorm (WienerMehlerCompletion.presentation N f) 2 μ := by
  obtain ⟨m, t, _, ht, hLaw⟩ := WienerGridRepresentation.exists_hasLaw_pair N G r f
  let S := WienerGridRepresentation.sites f
  let F : (Fin m → S → ℝ) → ℝ := fun z ↦ WienerGridRepresentation.evaluate m t S f
    (WienerGridRepresentation.realize N m t S z)
  let H : (Fin m → S → ℝ) → ℝ := fun z ↦ WienerGridRepresentation.evaluate m t S f
    (fun k y ↦ Real.exp (-(r : ℝ)) * WienerGridRepresentation.realize N m t S z k y)
  let ν := Measure.pi (fun _ : Fin m ↦ Measure.pi (fun _ : S ↦ gaussianReal 0 1))
  have hmF : Measurable F := (WienerGridRepresentation.measurable_evaluate m t S f).comp
    (by unfold WienerGridRepresentation.realize; fun_prop)
  have hmH : Measurable H := (WienerGridRepresentation.measurable_evaluate m t S f).comp
    (by unfold WienerGridRepresentation.realize; fun_prop)
  have hm : Measurable (fun z ↦ (F z, H z)) := hmF.prodMk hmH
  have h₁ := eLpNorm_comp_hasLaw hLaw
    (show AEStronglyMeasurable (Prod.fst : ℝ × ℝ → ℝ) (ν.map (fun z ↦ (F z, H z)))
      by fun_prop) 2
  have h₂ := eLpNorm_comp_hasLaw hLaw
    (show AEStronglyMeasurable (Prod.snd : ℝ × ℝ → ℝ) (ν.map (fun z ↦ (F z, H z)))
      by fun_prop) (ENNReal.ofReal p)
  have h₃ := eLpNorm_map_measure (p := 2)
    (show AEStronglyMeasurable (Prod.fst : ℝ × ℝ → ℝ) (ν.map (fun z ↦ (F z, H z)))
      by fun_prop) hm.aemeasurable
  have h₄ := eLpNorm_map_measure (p := ENNReal.ofReal p)
    (show AEStronglyMeasurable (Prod.snd : ℝ × ℝ → ℝ) (ν.map (fun z ↦ (F z, H z)))
      by fun_prop) hm.aemeasurable
  rw [h₃] at h₁
  rw [h₄] at h₂
  simp only [Function.comp_def] at h₁ h₂
  rw [h₁, h₂]
  exact WienerSquarefreeBridge.eLpNorm_realized_le N m t ht f p hp _ hc

/-- Sharp real-p hypercontractivity on the actual closed span of constructed Wiener integrals. -/
theorem eLpNorm_damping_le (p : ℝ) (hp : 2 ≤ p) (r : ℝ≥0)
    (hc : (p - 1) * Real.exp (-(r : ℝ)) ^ 2 ≤ 1)
    (X : Lp ℝ 2 μ) (hX : X ∈ WienerDamping.chaosSpace G N) :
    eLpNorm (WienerDamping.damping G N r X) (ENNReal.ofReal p) μ ≤ eLpNorm X 2 μ := by
  obtain ⟨f, hf⟩ := WienerMehlerCompletion.exists_approximation N G X hX
  have hd : Tendsto (fun n ↦ WienerDamping.damping G N r
      (WienerMehlerCompletion.presentation N (f n))) atTop
      (𝓝 (WienerDamping.damping G N r X)) :=
    ((WienerDamping.damping G N r).continuous.tendsto X).comp hf
  have hC : Tendsto (fun n ↦ eLpNorm (WienerMehlerCompletion.presentation N (f n)) 2 μ)
      atTop (𝓝 (eLpNorm X 2 μ)) := by
    simpa only [Lp.enorm_def, Function.comp_def] using (continuous_enorm.tendsto X).comp hf
  exact LpLimitBound.eLpNorm_le_of_tendsto_bounds hd hC
    (Eventually.of_forall (fun n ↦ eLpNorm_damping_presentation_le G N p hp r hc (f n)))

/-- The sharp finite bound proves genuine Lp membership after damping. -/
theorem memLp_damping (p : ℝ) (hp : 2 ≤ p) (r : ℝ≥0)
    (hc : (p - 1) * Real.exp (-(r : ℝ)) ^ 2 ≤ 1)
    (X : Lp ℝ 2 μ) (hX : X ∈ WienerDamping.chaosSpace G N) :
    MemLp (WienerDamping.damping G N r X) (ENNReal.ofReal p) μ :=
  (eLpNorm_damping_le G N p hp r hc X hX).trans_lt (Lp.eLpNorm_lt_top X)

end PAM.WienerHypercontractivity
