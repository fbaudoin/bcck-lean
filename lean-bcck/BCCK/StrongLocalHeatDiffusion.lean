module
public import BCCK.CountableJumpNeighborhoods
public import BCCK.DyadicCadlagContinuity
public import BCCK.HeatPathCrossingBound
public import BCCK.LocalFormCrossingRate
public import BCCK.OriginalHeatContraction
public import BCCK.RegularFormCutoff
public import BCCK.SourceClosedFormAssociation

/-! # The originally associated strongly local heat process has no jumps -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal InnerProductSpace BigOperators
noncomputable section

namespace BCCK.StrongLocalHeatDiffusion
open DyadicGridLaw DyadicClockApproximation DyadicJumpDetection
open SourceDirichletFormContract CountableJumpNeighborhoods

variable {X Ω V : Type*} [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ] [μ.IsOpenPosMeasure]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (d : SourceHeatKernelProperties.TransitionData μ p Ω)
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (hadapt : Adapted d.filtration d.path)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState d.law d.filtration d.path)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (r C : ℝ) (hr : 0 ≤ r) (hC : 0 ≤ C) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (j : V →L[ℝ] Lp ℝ 2 μ) (hDir : Dirichlet μ j)
  (hreg : Regular μ j) (hlocal : StronglyLocal μ j)
  (hassoc : ∀ f a : Lp ℝ 2 μ, (f,a) ∈ s.generator.graph ↔ ClosedFormAssociation.WeakGraph j f a)

include k s hadapt hsmp hp r C hr hC hu j hDir hreg hlocal hassoc in
theorem crossing_tendsto_zero (x : X) (δ : ℝ≥0) (hδ : 0 < δ) (L : ℕ) (box : Box X) :
    Tendsto (fun n ↦ d.law x (DyadicCadlagContinuity.crossing
      d.path box.left box.right δ L n)) atTop (𝓝 0) := by
  obtain ⟨u, f, hf, hfc, hu₁, huf, hufc, hufU⟩ := RegularFormCutoff.exists_cutoff μ j
    hreg hDir.markov box.left_compact box.left_neighborhood_open box.left_subset
  obtain ⟨v, g, hg, hgc, hv₁, hvg, hvgc, hvgV⟩ := RegularFormCutoff.exists_cutoff μ j
    hreg hDir.markov box.right_compact box.right_neighborhood_open box.right_subset
  let D : ℝ := C*(δ:ℝ)^(-r)
  let sym : ∀ t > 0, ∀ x y, p t x y = p t y x := fun t _ x y ↦ k.symmetric t x y
  let q : ℕ → ℝ := fun n ↦ inner ℝ (j u) (s.operator (mesh n) (j v))
  have hq : Tendsto (fun t : ℝ ↦ t⁻¹ * inner ℝ (j u) (s.operator t.toNNReal (j v)))
      (𝓝[>] 0) (𝓝 0) := LocalFormCrossingRate.tendsto_zero μ j hDir.injective s.operator
    s.continuous (OriginalHeatContraction.norm_apply_le μ p hp k.nonneg k.mass sym r C hu s)
    (OriginalHeatContraction.inner_operator μ p hp k.nonneg k.mass sym r C hu s)
    s.comp s.zero (SourceClosedFormAssociation.associated_graph μ p s j hassoc)
    hlocal u v hufc hvgc (box.disjoint_neighborhoods.mono hufU hvgV)
  have hm : Tendsto (fun n ↦ (mesh n : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_mesh_real,
      Eventually.of_forall fun n ↦ NNReal.coe_pos.mpr (mesh_pos n)⟩
  have hlimR : Tendsto (fun n ↦ ((L:ℝ)*D)*((mesh n : ℝ)⁻¹*q n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.toNNReal_coe, mul_zero, q] using
      (hq.comp hm).const_mul ((L:ℝ)*D)
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal (((L:ℝ)*D)*((mesh n : ℝ)⁻¹*q n)))
      atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlimR
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le)
  intro n
  let A := fun i ↦ {ω | d.path (δ + clock n i) ω ∈ box.left ∧
    d.path ((δ + clock n i) + mesh n) ω ∈ box.right}
  have he : DyadicCadlagContinuity.crossing d.path box.left box.right δ L n =
      ⋃ i ∈ Finset.range (L*2^n), A i := by
    ext ω
    simp [DyadicCadlagContinuity.crossing, A, clock_step, add_assoc, and_left_comm]
  have hA (i : ℕ) : d.law x (A i) ≤ ENNReal.ofReal (D*q n) := by
    have ht : 0 < δ + clock n i := add_pos_of_pos_of_nonneg hδ zero_le
    have hbound (y : X) : p (δ + clock n i : ℝ≥0) x y ≤ D := by
      apply (hu _ (NNReal.coe_pos.mpr ht) x y).trans
      apply mul_le_mul_of_nonneg_left _ hC
      exact Real.rpow_le_rpow_of_nonpos (NNReal.coe_pos.mpr hδ)
        (NNReal.coe_le_coe.mpr (le_add_of_nonneg_right (show 0 ≤ clock n i from zero_le)))
        (neg_nonpos.mpr hr)
    exact HeatPathCrossingBound.crossing_le μ p k d s hadapt hsmp x _ (mesh n) ht (mesh_pos n)
      D hbound box.left box.right box.left_open.measurableSet box.right_open.measurableSet
      (j u) (j v) f g hfc.measurable hgc.measurable hf hg
      (hu₁.mono subset_closure) (hv₁.mono subset_closure) huf hvg
  change d.law x (DyadicCadlagContinuity.crossing d.path box.left box.right δ L n) ≤ _
  rw [he]
  calc
    _ ≤ ∑ i ∈ Finset.range (L*2^n), d.law x (A i) :=
      measure_biUnion_finset_le (Finset.range _) A
    _ ≤ ∑ _i ∈ Finset.range (L*2^n), ENNReal.ofReal (D*q n) :=
      Finset.sum_le_sum fun i _ ↦ hA i
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      push_cast
      rw [coe_mesh, inv_inv]
      ring

include k s hadapt hsmp hp r C hr hC hu j hDir hreg hlocal hassoc in
/-- Strong locality implies diffusion for the original given càdlàg associated
heat process, under each original starting law. -/
theorem ae_continuous (x : X)
    (hcad : ∀ᵐ ω ∂d.law x, (∀ t, ContinuousWithinAt (fun a ↦ d.path a ω) (Ici t) t) ∧
      ∀ t, ∃ z, Tendsto (fun a ↦ d.path a ω) (𝓝[<] t) (𝓝 z)) :
    ∀ᵐ ω ∂d.law x, Continuous (fun t ↦ d.path t ω) := by
  obtain ⟨J, hJ, hsep⟩ := exists_countable_boxes X
  let : Countable J := hJ.to_subtype
  apply DyadicCadlagContinuity.ae_continuous (I := J) (d.law x) d.path
    (fun b ↦ b.val.left) (fun b ↦ b.val.right) hsep hcad
  intro box m L
  exact crossing_tendsto_zero μ p k d s hadapt hsmp hp r C hr hC hu j hDir hreg hlocal hassoc
    x (mesh m) (mesh_pos m) L box.val

end BCCK.StrongLocalHeatDiffusion
