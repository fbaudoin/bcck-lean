module

public import PAM.WienerCommonGrid
public import PAM.GaussianGridLaw

/-!
# Actual finite chronological presentations under independent Gaussian coordinates

The original presentation and its spectral damping have one joint represented law. Covariance
square roots act within time cells, so the common-grid chronology is preserved.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Matrix
open scoped Classical NNReal MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace PAM.WienerGridRepresentation

variable {V : Type*}

/-- The finitely used sites of one scalar or chronological atom. -/
def atomSites : WienerMehlerCompletion.Index V → Finset V
  | none => ∅
  | some k => (Finset.range k.1).image k.2.site

/-- Only sites actually used in the finite presentation enter the representation. -/
def sites (f : WienerMehlerCompletion.Index V →₀ ℝ) : Finset V :=
  f.support.biUnion atomSites

/-- Every used chronological slot belongs to the constructed finite spatial set. -/
theorem site_mem (f : WienerMehlerCompletion.Index V →₀ ℝ) (n : ℕ)
    (R : OrderedWienerCompletion.Rectangle V) (hR : some (n, R) ∈ f.support)
    (i : ℕ) (hi : i < n) : R.site i ∈ sites f := by
  classical
  unfold sites
  exact Finset.mem_biUnion.mpr ⟨some (n, R), hR,
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩⟩

/-- A finite array is extended by zero only outside its used coordinates. -/
def extendArray (m : ℕ) (S : Finset V) (X : Fin m → S → ℝ) (j : ℕ) (y : V) : ℝ :=
  if hj : j < m then if hy : y ∈ S then X ⟨j, hj⟩ ⟨y, hy⟩ else 0 else 0

/-- The literal common-grid polynomial on a finite array. -/
def evaluate (m : ℕ) (t : ℕ → ℝ≥0) (S : Finset V)
    (f : WienerMehlerCompletion.Index V →₀ ℝ) (X : Fin m → S → ℝ) : ℝ :=
  WienerCommonGrid.refined m t f (extendArray m S X)

/-- Literal finite-array evaluation is measurable, before any distribution is used. -/
theorem measurable_evaluate (m : ℕ) (t : ℕ → ℝ≥0) (S : Finset V)
    (f : WienerMehlerCompletion.Index V →₀ ℝ) : Measurable (evaluate m t S f) := by
  classical
  have he (j : ℕ) (y : V) : Measurable (fun X : Fin m → S → ℝ ↦ extendArray m S X j y) := by
    unfold extendArray
    split_ifs <;> fun_prop
  unfold evaluate WienerCommonGrid.refined Finsupp.sum
  apply Finset.measurable_sum
  intro k _
  apply measurable_const.mul
  cases k with
  | none => exact measurable_const
  | some k =>
    apply Finset.measurable_sum
    intro a _
    exact Finset.measurable_prod _ (fun _ _ ↦ he _ _)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (N : IntrinsicSimpleIntegral.Noise Ω V μ)

omit [μ.IsComplete] in
/-- Restricting to the used sites and cells changes no literal refined value. -/
theorem evaluate_increment (m : ℕ) (t : ℕ → ℝ≥0)
    (f : WienerMehlerCompletion.Index V →₀ ℝ) (c : ℝ) (ω : Ω) :
    evaluate m t (sites f) f
      (fun j y ↦ c * GaussianGridLaw.increment N (t j) (t (j + 1)) y.val ω) =
    WienerCommonGrid.refined m t f
      (fun j y ↦ c * GaussianGridLaw.increment N (t j) (t (j + 1)) y ω) := by
  classical
  unfold evaluate WienerCommonGrid.refined Finsupp.sum
  apply Finset.sum_congr rfl
  intro k hk
  dsimp only
  apply congrArg (f k * ·)
  apply WienerCommonGrid.refinedAtom_congr
  intro n R h i hi j hj
  have hy := site_mem f n R (h ▸ hk) i hi
  simp only [extendArray, hj, hy, dite_true]

/-- The actual presentation has a finite-array representative on the common grid. -/
theorem presentation_ae (m : ℕ) (t : ℕ → ℝ≥0) (ht : StrictMonoOn t (Iic m))
    (f : WienerMehlerCompletion.Index V →₀ ℝ)
    (hend : ∀ n R, some (n, R) ∈ f.support → ∀ i < n,
      (∃ j ≤ m, t j = R.left i) ∧ (∃ j ≤ m, t j = R.right i)) :
    (WienerMehlerCompletion.presentation N f : Ω → ℝ) =ᵐ[μ]
      (fun ω ↦ evaluate m t (sites f) f
        (fun j y ↦ GaussianGridLaw.increment N (t j) (t (j + 1)) y.val ω)) := by
  refine (WienerCommonGrid.presentation_ae_refined N ht f hend).trans ?_
  exact Filter.Eventually.of_forall (fun ω ↦ by
    simpa only [one_mul, GaussianGridLaw.increment] using
    (evaluate_increment N m t f 1 ω).symm)

/-- The same finite array represents actual spectral damping with the exact coordinate factor. -/
theorem damping_ae (G : LocallyFiniteGraph.WeightedGraph V) (r : ℝ≥0)
    (m : ℕ) (t : ℕ → ℝ≥0) (ht : StrictMonoOn t (Iic m))
    (f : WienerMehlerCompletion.Index V →₀ ℝ)
    (hend : ∀ n R, some (n, R) ∈ f.support → ∀ i < n,
      (∃ j ≤ m, t j = R.left i) ∧ (∃ j ≤ m, t j = R.right i)) :
    (WienerDamping.damping G N r (WienerMehlerCompletion.presentation N f) : Ω → ℝ) =ᵐ[μ]
      (fun ω ↦ evaluate m t (sites f) f (fun j y ↦ Real.exp (-(r : ℝ)) *
        GaussianGridLaw.increment N (t j) (t (j + 1)) y.val ω)) := by
  refine (WienerCommonGrid.damping_presentation_ae_refined N G r ht f hend).trans ?_
  exact Filter.Eventually.of_forall (fun ω ↦ (evaluate_increment N m t f _ ω).symm)

omit [μ.IsComplete] in
/-- The explicit blockwise square-root realization on independent coordinates. -/
def realize (m : ℕ) (t : ℕ → ℝ≥0) (S : Finset V) (z : Fin m → S → ℝ)
    (k : Fin m) : S → ℝ :=
  CFC.sqrt (GaussianGridLaw.cellCovariance N t (fun y : S ↦ y.val) k) *ᵥ z k

omit [μ.IsComplete] in
/-- Coordinate damping commutes exactly with the covariance-preserving realization. -/
theorem realize_scale (m : ℕ) (t : ℕ → ℝ≥0) (S : Finset V) (c : ℝ)
    (z : Fin m → S → ℝ) :
    realize N m t S (fun k y ↦ c * z k y) = fun k y ↦ c * realize N m t S z k y := by
  funext k y
  simp only [realize, mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- One independent-coordinate polynomial pair represents the original and damped values. -/
theorem hasLaw_pair (G : LocallyFiniteGraph.WeightedGraph V) (r : ℝ≥0)
    (m : ℕ) (t : ℕ → ℝ≥0) (hmono : Monotone t) (ht : StrictMonoOn t (Iic m))
    (f : WienerMehlerCompletion.Index V →₀ ℝ)
    (hend : ∀ n R, some (n, R) ∈ f.support → ∀ i < n,
      (∃ j ≤ m, t j = R.left i) ∧ (∃ j ≤ m, t j = R.right i)) :
    HasLaw (fun ω ↦ ((WienerMehlerCompletion.presentation N f : Ω → ℝ) ω,
      (WienerDamping.damping G N r (WienerMehlerCompletion.presentation N f) : Ω → ℝ) ω))
      ((Measure.pi (fun _ : Fin m ↦ Measure.pi (fun _ : sites f ↦ gaussianReal 0 1))).map
        (fun z ↦ (evaluate m t (sites f) f (realize N m t (sites f) z),
          evaluate m t (sites f) f
            (fun k y ↦ Real.exp (-(r : ℝ)) * realize N m t (sites f) z k y)))) μ := by
  classical
  let F : (Fin m → sites f → ℝ) → ℝ × ℝ := fun X ↦
    (evaluate m t (sites f) f X,
      evaluate m t (sites f) f (fun k y ↦ Real.exp (-(r : ℝ)) * X k y))
  have hF : Measurable F := (measurable_evaluate m t (sites f) f).prodMk
    ((measurable_evaluate m t (sites f) f).comp (by fun_prop))
  have hR : Measurable (realize N m t (sites f)) := by
    unfold realize
    fun_prop
  have hX := GaussianGridLaw.hasLaw_independent_representation N t hmono
    (fun y : sites f ↦ y.val) m
  have hMap : HasLaw F ((μ.map (fun ω (k : Fin m) (y : sites f) ↦
      GaussianGridLaw.increment N (t k) (t (k + 1)) y.val ω)).map F)
      (μ.map (fun ω (k : Fin m) (y : sites f) ↦
        GaussianGridLaw.increment N (t k) (t (k + 1)) y.val ω)) := ⟨hF.aemeasurable, rfl⟩
  rw [hX.map_eq] at hMap
  have h := hMap.comp hX
  change Measurable (fun (z : Fin m → sites f → ℝ) (k : Fin m) ↦
    CFC.sqrt (GaussianGridLaw.cellCovariance N t (fun y : sites f ↦ y.val) k) *ᵥ z k) at hR
  rw [Measure.map_map hF hR] at h
  apply h.congr
  filter_upwards [presentation_ae N m t ht f hend, damping_ae N G r m t ht f hend]
    with ω hp hd
  exact Prod.ext hp hd

/-- Every actual finite presentation has the constructed joint representation, with no
representation law or norm estimate assumed as a premise. -/
theorem exists_hasLaw_pair (G : LocallyFiniteGraph.WeightedGraph V) (r : ℝ≥0)
    (f : WienerMehlerCompletion.Index V →₀ ℝ) :
    ∃ (m : ℕ) (t : ℕ → ℝ≥0), Monotone t ∧ StrictMonoOn t (Iic m) ∧
      HasLaw (fun ω ↦ ((WienerMehlerCompletion.presentation N f : Ω → ℝ) ω,
        (WienerDamping.damping G N r (WienerMehlerCompletion.presentation N f) : Ω → ℝ) ω))
        ((Measure.pi (fun _ : Fin m ↦ Measure.pi (fun _ : sites f ↦ gaussianReal 0 1))).map
          (fun z ↦ (evaluate m t (sites f) f (realize N m t (sites f) z),
            evaluate m t (sites f) f
              (fun k y ↦ Real.exp (-(r : ℝ)) * realize N m t (sites f) z k y)))) μ := by
  obtain ⟨m, t, hmono, ht, hend⟩ := WienerCommonGrid.exists_monotone_common_grid f.support
  exact ⟨m, t, hmono, ht, hasLaw_pair N G r m t hmono ht f hend⟩

end PAM.WienerGridRepresentation
