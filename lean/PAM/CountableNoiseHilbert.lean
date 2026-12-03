module

public import PAM.OrderedWienerFirst
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Countable spatial covariance and deterministic noise Hilbert spaces

Countably many physical coordinate vectors span a dense subspace, without
any uniform diagonal covariance bound or mass bound. The full deterministic
time space is then separable by the separability theorem for genuine Lp.
-/

@[expose] public section
open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
namespace PAM.CountableNoiseHilbert
variable {V : Type*}

/-- Every finite physical function is a finite linear combination of coordinates. -/
theorem embed_mem_coordinate_span (D : SpatialCovarianceHilbert.Geometry V)
    (f : SpatialCovarianceHilbert.Finite D) :
    SpatialCovarianceHilbert.embed D f ∈ Submodule.span ℝ
      (range (fun x ↦ SpatialCovarianceHilbert.embed D
        (SpatialCovarianceHilbert.single D x 1))) := by
  classical
  have he : SpatialCovarianceHilbert.embed D f =
      ∑ x ∈ (SpatialCovarianceHilbert.physical D f).support,
        (SpatialCovarianceHilbert.physical D f x) • SpatialCovarianceHilbert.embed D
          (SpatialCovarianceHilbert.single D x 1) := by
    simp_rw [← SpatialCovarianceHilbert.embed_single_smul]
    rw [← map_sum]
    congr 1
    exact (Finsupp.sum_single _).symm
  rw [he]
  apply Submodule.sum_mem
  intro x hx
  exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self x))

/-- Arbitrary countable covariance geometries have separable actual completions. -/
instance spatial_separable [Countable V] (D : SpatialCovarianceHilbert.Geometry V) :
    SeparableSpace (SpatialCovarianceHilbert.Hilbert D) := by
  apply isSeparable_univ_iff.mp
  have hs := (countable_range (fun x ↦ SpatialCovarianceHilbert.embed D
    (SpatialCovarianceHilbert.single D x 1))).isSeparable.span (R := ℝ) |>.closure
  apply hs.mono
  intro x _
  apply closure_mono _ (SpatialCovarianceHilbert.denseRange_embed D x)
  rintro y ⟨f, rfl⟩
  exact embed_mem_coordinate_span D f

/-- The original full time/spatial first-integral domain is second countable. -/
instance domain_secondCountable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [μ.IsComplete] [Countable V] (G : LocallyFiniteGraph.WeightedGraph V)
    (N : IntrinsicSimpleIntegral.Noise Ω V μ) :
    SecondCountableTopology (OrderedWienerFirst.Domain G N) := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  unfold OrderedWienerFirst.Domain
  infer_instance


/-- Every orthonormal family in a separable real Hilbert space has countable index. -/
theorem countable_orthonormal {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [SeparableSpace H] (e : ι → H) (he : Orthonormal ℝ e) :
    Countable ι := by
  have hd (i j : ι) (hij : i ≠ j) : 1 ≤ dist (e i) (e j) := by
    have hsq := norm_sub_sq_real (e i) (e j)
    rw [he.norm_eq_one i, he.norm_eq_one j, he.inner_eq_zero hij] at hsq
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (e i - e j)]
  have hp : Pairwise (fun i j ↦ Disjoint
      (Metric.ball (e i) (1 / 2 : ℝ)) (Metric.ball (e j) (1 / 2 : ℝ))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    have hi' := Metric.mem_ball.mp hi
    have hj' := Metric.mem_ball.mp hj
    have ht := dist_triangle (e i) z (e j)
    rw [dist_comm (e i) z] at ht
    linarith [hd i j hij]
  exact hp.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
    (fun i ↦ ⟨e i, Metric.mem_ball_self (by norm_num)⟩)

/-- Existence includes finite dimensional and zero spaces; no artificial infinite basis. -/
theorem exists_countable_basis {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] :
    ∃ s : Set H, Countable s ∧ Nonempty (HilbertBasis s ℝ H) := by
  obtain ⟨s, b, _⟩ := exists_hilbertBasis ℝ H
  exact ⟨s, countable_orthonormal b b.orthonormal, ⟨b⟩⟩

end PAM.CountableNoiseHilbert
