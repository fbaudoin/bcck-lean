module

public import PAM.SquarefreeExpansion
public import PAM.WienerGridRepresentation

/-!
# Sharp bounds on the actual represented chronological polynomials

Strict chronological cell selection makes every product of covariance rows squarefree in the
independent scalar coordinates. The sharp estimate applies to the full signed presentation.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Matrix
open scoped Classical NNReal ENNReal BigOperators MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace PAM.WienerSquarefreeBridge

variable {V : Type*}

/-- A blockwise linear map evaluated on a flattened independent coordinate array. -/
def transformed (m : ℕ) (t : ℕ → ℝ≥0) (f : WienerMehlerCompletion.Index V →₀ ℝ)
    (A : Fin m → Matrix (WienerGridRepresentation.sites f)
      (WienerGridRepresentation.sites f) ℝ)
    (z : Fin m × WienerGridRepresentation.sites f → ℝ) : ℝ :=
  WienerGridRepresentation.evaluate m t (WienerGridRepresentation.sites f) f
    (fun k y ↦ ∑ j, A k y j * z (k, j))

/-- A single refined chronological atom has an actual signed squarefree expansion. -/
theorem atom_mem (m : ℕ) (t : ℕ → ℝ≥0) (ht : StrictMonoOn t (Iic m))
    (f : WienerMehlerCompletion.Index V →₀ ℝ)
    (A : Fin m → Matrix (WienerGridRepresentation.sites f)
      (WienerGridRepresentation.sites f) ℝ)
    (k : WienerMehlerCompletion.Index V) (hk : k ∈ f.support) :
    (fun z : Fin m × WienerGridRepresentation.sites f → ℝ ↦
      WienerCommonGrid.refinedAtom m t
        (WienerGridRepresentation.extendArray m (WienerGridRepresentation.sites f)
          (fun l y ↦ ∑ j, A l y j * z (l, j))) k) ∈
      SquarefreeExpansion.space (Fin m × WienerGridRepresentation.sites f) := by
  classical
  cases k with
  | none => exact SquarefreeExpansion.const_mem 1
  | some k =>
    have hterm (a : WienerCommonGrid.Selections m t k.1 k.2) :
        (fun z : Fin m × WienerGridRepresentation.sites f → ℝ ↦ ∏ i : Fin k.1,
          WienerGridRepresentation.extendArray m (WienerGridRepresentation.sites f)
            (fun l y ↦ ∑ j, A l y j * z (l, j)) (a i).val (k.2.site i)) ∈
          SquarefreeExpansion.space (Fin m × WienerGridRepresentation.sites f) := by
      have hcell (i : Fin k.1) : (a i).val < m :=
        Finset.mem_range.mp (Finset.mem_filter.mp (a i).property).1
      have hsite (i : Fin k.1) : k.2.site i ∈ WienerGridRepresentation.sites f :=
        WienerGridRepresentation.site_mem f k.1 k.2 hk i i.isLt
      let cell (i : Fin k.1) : Fin m := ⟨(a i).val, hcell i⟩
      let v (i : Fin k.1) (j : WienerGridRepresentation.sites f) := (cell i, j)
      let B (i : Fin k.1) (j : WienerGridRepresentation.sites f) :=
        A (cell i) ⟨k.2.site i, hsite i⟩ j
      have hv (d : Fin k.1 → WienerGridRepresentation.sites f) :
          Function.Injective (fun i ↦ v i (d i)) := by
        intro i j he
        apply (WienerCommonGrid.selections_strictMono ht k.2 a).injective
        exact congrArg (fun p : Fin m × WienerGridRepresentation.sites f ↦ p.1.val) he
      have h := SquarefreeExpansion.prod_linear_mem v B hv
      convert h using 1
      funext z
      apply Finset.prod_congr rfl
      intro i _
      simp only [WienerGridRepresentation.extendArray, hcell i, hsite i, dite_true]
      rfl
    have h := (SquarefreeExpansion.space (Fin m × WienerGridRepresentation.sites f)).sum_mem
      (t := Finset.univ) (fun a _ ↦ hterm a)
    convert h using 1
    funext z
    simp only [WienerCommonGrid.refinedAtom, Finset.sum_apply]

/-- Every signed mixed-order presentation retains one squarefree expansion after realization. -/
theorem transformed_mem (m : ℕ) (t : ℕ → ℝ≥0) (ht : StrictMonoOn t (Iic m))
    (f : WienerMehlerCompletion.Index V →₀ ℝ)
    (A : Fin m → Matrix (WienerGridRepresentation.sites f)
      (WienerGridRepresentation.sites f) ℝ) :
    transformed m t f A ∈ SquarefreeExpansion.space
      (Fin m × WienerGridRepresentation.sites f) := by
  classical
  have h := (SquarefreeExpansion.space (Fin m × WienerGridRepresentation.sites f)).sum_mem
    (t := f.support) (fun k hk ↦
      (SquarefreeExpansion.space (Fin m × WienerGridRepresentation.sites f)).smul_mem
        (f k) (atom_mem m t ht f A k hk))
  convert h using 1
  funext z
  simp only [transformed, WienerGridRepresentation.evaluate, WienerCommonGrid.refined,
    Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The realized whole presentation satisfies the sharp real-p estimate on its product law. -/
theorem eLpNorm_realized_le (m : ℕ) (t : ℕ → ℝ≥0) (ht : StrictMonoOn t (Iic m))
    (f : WienerMehlerCompletion.Index V →₀ ℝ)
    (p : ℝ) (hp : 2 ≤ p) (c : ℝ) (hc : (p - 1) * c ^ 2 ≤ 1) :
    eLpNorm (fun z : Fin m → WienerGridRepresentation.sites f → ℝ ↦
      WienerGridRepresentation.evaluate m t (WienerGridRepresentation.sites f) f
        (fun k y ↦ c * WienerGridRepresentation.realize N m t
          (WienerGridRepresentation.sites f) z k y)) (ENNReal.ofReal p)
        (Measure.pi (fun _ : Fin m ↦
          Measure.pi (fun _ : WienerGridRepresentation.sites f ↦ gaussianReal 0 1))) ≤
      eLpNorm (fun z : Fin m → WienerGridRepresentation.sites f → ℝ ↦
        WienerGridRepresentation.evaluate m t (WienerGridRepresentation.sites f) f
          (WienerGridRepresentation.realize N m t (WienerGridRepresentation.sites f) z)) 2
        (Measure.pi (fun _ : Fin m ↦
          Measure.pi (fun _ : WienerGridRepresentation.sites f ↦ gaussianReal 0 1))) := by
  let S := WienerGridRepresentation.sites f
  let A (k : Fin m) := CFC.sqrt (GaussianGridLaw.cellCovariance N t (fun y : S ↦ y.val) k)
  let F : (Fin m → S → ℝ) → ℝ := fun z ↦ WienerGridRepresentation.evaluate m t S f
    (WienerGridRepresentation.realize N m t S z)
  have hF : Measurable F := (WienerGridRepresentation.measurable_evaluate m t S f).comp
    (by unfold WienerGridRepresentation.realize; fun_prop)
  have hFc : Measurable (fun z : Fin m → S → ℝ ↦ F (fun k y ↦ c * z k y)) :=
    hF.comp (by fun_prop)
  have h := SquarefreeExpansion.eLpNorm_scaled_le (transformed_mem m t ht f A) p hp c hc
  have hmp := SquarefreeExpansion.measurePreserving_curry (I := Fin m) (L := S)
  have h₁ := eLpNorm_comp_measurePreserving hFc.aestronglyMeasurable hmp
    (p := ENNReal.ofReal p)
  have h₂ := eLpNorm_comp_measurePreserving hF.aestronglyMeasurable hmp (p := 2)
  have hflat (z : Fin m × S → ℝ) : F (fun k y ↦ z (k, y)) = transformed m t f A z := by
    rfl
  have hflatc (z : Fin m × S → ℝ) : F (fun k y ↦ c * z (k, y)) =
      transformed m t f A (fun j ↦ c * z j) := hflat (fun j ↦ c * z j)
  simp only [Function.comp_def] at h₁ h₂
  simp_rw [hflatc] at h₁
  simp_rw [hflat] at h₂
  rw [h₁, h₂] at h
  simpa only [F, WienerGridRepresentation.realize_scale] using h

end PAM.WienerSquarefreeBridge
