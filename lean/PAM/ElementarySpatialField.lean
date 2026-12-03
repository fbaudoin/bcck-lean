module

public import PAM.GraphSpatialCovariance
public import PAM.SpatialStepIsometry
public import PAM.HilbertStepLp

/-!
# Actual elementary spatial Hilbert fields

The intrinsic elementary coefficients already include the physical vertex mass.
Dividing by that strictly positive original mass recovers physical spatial
values. The original graph and its covariance Hilbert geometry are unchanged.
Arbitrary overlapping presentations are refined in time, retaining repeated
sites, to prove the spatial time norm identity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators Classical

namespace PAM.ElementarySpatialField

noncomputable section

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The physical spatial vector for one mass-absorbed elementary coefficient. -/
def atomVector (A : IntrinsicSimpleIntegral.Atom N) :
    SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N) :=
  (G.mass A.site)⁻¹ • SpatialCovarianceHilbert.embed (SpatialCovarianceHilbert.ofGraphNoise G N)
    (SpatialCovarianceHilbert.single _ A.site 1)

/-- The actual Hilbert-valued elementary process, on its original `(a,b]`. -/
def atomField (A : IntrinsicSimpleIntegral.Atom N) : ℝ≥0 → Ω →
    SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N) :=
  fun t ω ↦ PredictableStep.step A.left A.right A.coefficient t ω • atomVector G N A

/-- A linear evaluation of actual elementary presentations into spatial fields. -/
def fieldMap : IntrinsicSimpleIntegral.Raw N →ₗ[ℝ] (ℝ≥0 → Ω →
    SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N)) :=
  Finsupp.linearCombination ℝ (atomField G N)

/-- Evaluation as the finite sum of original mass-corrected elementary steps. -/
theorem fieldMap_apply (r : IntrinsicSimpleIntegral.Raw N) (t : ℝ≥0) (ω : Ω) :
    fieldMap G N r t ω = ∑ A ∈ r.support,
      PredictableStep.step A.left A.right (fun ω ↦ r A * A.coefficient ω) t ω •
        atomVector G N A := by
  simp only [fieldMap, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    Pi.smul_apply, atomField, smul_smul]
  apply Finset.sum_congr rfl
  intro A hA
  by_cases ht : t ∈ Ioc A.left A.right <;> simp [PredictableStep.step, ht]

/-- The finite spatial process is strongly predictable for the completed natural
filtration, using arbitrary L² coefficients at their original left endpoints. -/
theorem stronglyPredictable_fieldMap (r : IntrinsicSimpleIntegral.Raw N) :
    IsStronglyPredictable
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) (fieldMap G N r) := by
  have heq : fieldMap G N r = fun t ω ↦ ∑ A ∈ r.support,
      PredictableStep.step A.left A.right (fun ω ↦ r A * A.coefficient ω) t ω •
        atomVector G N A := by
    funext t ω
    exact fieldMap_apply G N r t ω
  rw [heq]
  exact FiniteHilbertEnergy.stronglyPredictable _ r.support (atomVector G N)
    IntrinsicSimpleIntegral.Atom.left IntrinsicSimpleIntegral.Atom.right _
    (fun A _ ↦ A.measurable.const_mul (r A))

/-- Hilbert-valued random rows are L² by the continuous scalar-to-vector map. -/
theorem memLp_spatialRow (r : IntrinsicSimpleIntegral.Raw N)
    (A : IntrinsicSimpleIntegral.Atom N) :
    MemLp (fun ω ↦ (r A * A.coefficient ω) • atomVector G N A) 2 μ := by
  exact (A.memLp.const_mul (r A)).continuousLinearMap_comp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (atomVector G N A))

/-- The actual field is a finite collection of Hilbert-valued time rows,
without any assumption that their intervals are disjoint. -/
theorem fieldMap_eq_stepField (r : IntrinsicSimpleIntegral.Raw N) :
    fieldMap G N r = HilbertStepEnergy.field r.support
      IntrinsicSimpleIntegral.Atom.left IntrinsicSimpleIntegral.Atom.right
      (fun A ω ↦ (r A * A.coefficient ω) • atomVector G N A) := by
  funext t ω
  rw [fieldMap_apply]
  apply Finset.sum_congr rfl
  intro A hA
  by_cases ht : t ∈ Ioc A.left A.right <;> simp [PredictableStep.step, ht]

/-- Every actual elementary spatial field belongs to the genuine product L²
space for Lebesgue nonnegative time and the original sample measure. -/
theorem memLp_fieldMap (r : IntrinsicSimpleIntegral.Raw N) :
    MemLp (fun p : ℝ≥0 × Ω ↦ fieldMap G N r p.1 p.2) 2
      (HilbertStepEnergy.timeMeasure.prod μ) := by
  have := N.gaussian.isProbabilityMeasure
  rw [fieldMap_eq_stepField]
  exact HilbertStepLp.memLp_field r.support _ _ _ (fun A _ ↦ memLp_spatialRow G N r A)

/-- The field's squared norm is product integrable, before applying Fubini. -/
theorem integrable_norm_fieldMap_sq (r : IntrinsicSimpleIntegral.Raw N) :
    Integrable (fun p : ℝ≥0 × Ω ↦ ‖fieldMap G N r p.1 p.2‖ ^ 2)
      (HilbertStepEnergy.timeMeasure.prod μ) :=
  (memLp_fieldMap G N r).integrable_norm_pow (by norm_num : 2 ≠ 0)

/-- The product energy equals the time integral of expected spatial energy.
This is Fubini for a proved integrable function, not an assumed exchange. -/
theorem integral_norm_fieldMap_sq (r : IntrinsicSimpleIntegral.Raw N) :
    (∫ p : ℝ≥0 × Ω, ‖fieldMap G N r p.1 p.2‖ ^ 2
      ∂(HilbertStepEnergy.timeMeasure.prod μ)) =
      ∫ t, (∫ ω, ‖fieldMap G N r t ω‖ ^ 2 ∂μ) ∂HilbertStepEnergy.timeMeasure := by
  have := N.gaussian.isProbabilityMeasure
  exact integral_prod _ (integrable_norm_fieldMap_sq G N r)

/-- Physical coefficients on a refined cell. The mass division reverses the
mass absorption in the original intrinsic integral's coefficient convention. -/
def cellCoefficient (r : IntrinsicSimpleIntegral.Raw N) (t : ℕ → ℝ≥0)
    (k : ℕ) (A : IntrinsicSimpleIntegral.Atom N) (ω : Ω) : ℝ :=
  if A.left ≤ t k ∧ t (k + 1) ≤ A.right then
    (r A * A.coefficient ω) / G.mass A.site else 0

/-- Cell coefficients remain past measurable and L²; only filtration
monotonicity is used when a cell is active. -/
theorem cellCoefficient_admissible (r : IntrinsicSimpleIntegral.Raw N)
    (t : ℕ → ℝ≥0) (k : ℕ) (A : IntrinsicSimpleIntegral.Atom N) :
    Measurable[SpatialNoiseFiltration.completedNatural N.W N.measurable μ (t k)]
      (cellCoefficient G N r t k A) ∧ MemLp (cellCoefficient G N r t k A) 2 μ := by
  by_cases h : A.left ≤ t k ∧ t (k + 1) ≤ A.right
  · have heq : cellCoefficient G N r t k A =
        (fun ω ↦ (r A * A.coefficient ω) / G.mass A.site) := by
      funext ω
      exact ite_eq_left h
    rw [heq]
    exact ⟨((A.measurable.const_mul (r A)).div_const _).mono
      ((SpatialNoiseFiltration.completedNatural N.W N.measurable μ).mono h.1) le_rfl,
      by simpa only [div_eq_mul_inv] using
        (A.memLp.const_mul (r A)).mul_const (G.mass A.site)⁻¹⟩
  · have heq : cellCoefficient G N r t k A = (fun _ ↦ 0) := by
      funext ω
      exact ite_eq_right h
    rw [heq]
    exact ⟨measurable_const, MemLp.zero⟩

/-- Physical masses cancel exactly when a refined coefficient is reinserted
into the stochastic increment sum. -/
theorem mass_mul_cellCoefficient (r : IntrinsicSimpleIntegral.Raw N)
    (t : ℕ → ℝ≥0) (k : ℕ) (A : IntrinsicSimpleIntegral.Atom N) (ω : Ω) :
    G.mass A.site * cellCoefficient G N r t k A ω =
      if A.left ≤ t k ∧ t (k + 1) ≤ A.right then r A * A.coefficient ω else 0 := by
  by_cases h : A.left ≤ t k ∧ t (k + 1) ≤ A.right
  · simp only [cellCoefficient, h, and_self, ite_true]
    field_simp [show G.mass A.site ≠ 0 from ne_of_gt (G.mass_pos A.site)]
  · simp [cellCoefficient, h]

/-- Exact pointwise spatial time refinement. Atom indices are retained, so
repeated sites and covariance degeneracies need no choice of representatives. -/
theorem fieldMap_eq_refined (r : IntrinsicSimpleIntegral.Raw N)
    (n : ℕ) (t : ℕ → ℝ≥0) (ht : StrictMonoOn t (Iic n))
    (ha : ∀ A ∈ r.support, ∃ p ≤ n, t p = A.left)
    (hb : ∀ A ∈ r.support, ∃ p ≤ n, t p = A.right) :
    fieldMap G N r = SpatialStepIsometry.field (SpatialCovarianceHilbert.ofGraphNoise G N)
      (Finset.range n) (fun _ ↦ r.support) t (fun k ↦ t (k + 1))
      (fun _ A ↦ A.site) (cellCoefficient G N r t) := by
  funext s ω
  rw [fieldMap_apply, SpatialStepIsometry.field_eq_steps, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A hA
  rw [CommonTimeRefinement.step_eq_sum_cells ht (ha A hA) (hb A hA) A.ordered,
    Finset.sum_smul, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : A.left ≤ t k ∧ t (k + 1) ≤ A.right
  · by_cases hs : s ∈ Ioc (t k) (t (k + 1)) <;>
      simp [h, cellCoefficient, PredictableStep.step, hs, atomVector, div_eq_mul_inv,
        smul_smul]
  · simp [h, cellCoefficient, PredictableStep.step]

/-- Exact refinement of the original mass-absorbed stochastic increments into
physical coefficients on chronological cells. -/
theorem rawIntegralMap_eq_refined (r : IntrinsicSimpleIntegral.Raw N)
    (n : ℕ) (t : ℕ → ℝ≥0) (ht : StrictMonoOn t (Iic n))
    (ha : ∀ A ∈ r.support, ∃ p ≤ n, t p = A.left)
    (hb : ∀ A ∈ r.support, ∃ p ≤ n, t p = A.right) :
    IntrinsicSimpleIntegral.rawIntegralMap N r =
      PartitionItoIsometry.partitionIntegral N.W (Finset.range n) (fun _ ↦ r.support)
        t (fun k ↦ t (k + 1)) (fun _ A ↦ A.site)
        (fun k A ω ↦ G.mass A.site * cellCoefficient G N r t k A ω) := by
  funext ω
  rw [IntrinsicSimpleIntegral.rawIntegralMap_eq_sum]
  simp only [PartitionItoIsometry.partitionIntegral, SimpleStochasticIntegral.sumIntegral,
    mass_mul_cellCoefficient]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A hA
  rw [CommonTimeRefinement.increment_eq_sum_cells ht (ha A hA) (hb A hA) A.ordered
    (fun s ↦ N.W s A.site ω),
    Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k hk
  split_ifs <;> simp

/-- The intrinsic elementary integral has exactly the actual spatial Hilbert
time norm. The finite grid is constructed from the presentation's endpoints. -/
theorem norm_integralMap_sq (r : IntrinsicSimpleIntegral.Raw N) :
    ‖IntrinsicSimpleIntegral.integralMap N r‖ ^ 2 =
      ∫ t, (∫ ω, ‖fieldMap G N r t ω‖ ^ 2 ∂μ) ∂HilbertStepEnergy.timeMeasure := by
  let E := r.support.image IntrinsicSimpleIntegral.Atom.left ∪
    r.support.image IntrinsicSimpleIntegral.Atom.right
  obtain ⟨n, t, ht, hg⟩ := CommonTimeRefinement.exists_grid E
  have ha A (hA : A ∈ r.support) :=
    hg A.left (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hA))
  have hb A (hA : A ∈ r.support) :=
    hg A.right (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hA))
  have hab k (hk : k ∈ Finset.range n) : t k ≤ t (k + 1) :=
    ht.monotoneOn (by simp only [mem_Iic]; have := Finset.mem_range.mp hk; omega)
      (by simp only [mem_Iic]; have := Finset.mem_range.mp hk; omega) (by omega)
  have hsep k (hk : k ∈ Finset.range n) l (hl : l ∈ Finset.range n) (hkl : k < l) :
      t (k + 1) ≤ t l :=
    ht.monotoneOn (by simp only [mem_Iic]; have := Finset.mem_range.mp hk; omega)
      (by simp only [mem_Iic]; have := Finset.mem_range.mp hl; omega) (by omega)
  calc
    ‖IntrinsicSimpleIntegral.integralMap N r‖ ^ 2 =
        ∫ ω, (IntrinsicSimpleIntegral.rawIntegralMap N r ω)^2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2Pairing.inner_eq_integral_mul]
      apply integral_congr_ae
      filter_upwards [IntrinsicSimpleIntegral.integralMap_ae_eq N r] with ω hω
      simp only [hω, pow_two]
    _ = _ := by
      rw [rawIntegralMap_eq_refined G N r n t ht ha hb,
        fieldMap_eq_refined G N r n t ht ha hb]
      exact SpatialStepIsometry.ito_isometry (SpatialCovarianceHilbert.ofGraphNoise G N)
        N.W N.measurable N.gaussian N.centered N.moment (Finset.range n)
        (fun _ ↦ r.support) t (fun k ↦ t (k + 1)) (fun _ A ↦ A.site)
        (cellCoefficient G N r t) hab hsep
        (fun k _ A _ ↦ (cellCoefficient_admissible G N r t k A).1)
        (fun k _ A _ ↦ (cellCoefficient_admissible G N r t k A).2)

end

end PAM.ElementarySpatialField
