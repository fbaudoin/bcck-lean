module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.UniformSpace.Closeds

/-! # The compact source gasket in the Euclidean plane -/

@[expose] public section
open Set Function TopologicalSpace
open scoped NNReal
noncomputable section

namespace BCCK.GasketCompactSet
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The actual three Euclidean vertices in the source construction. -/
def vertex (i : Fin 3) : Plane :=
  ![0, WithLp.toLp 2 ![1,0], WithLp.toLp 2 ![1/2, Real.sqrt 3/2]] i

/-- The literal affine maps fixing the three source vertices. -/
def map (i : Fin 3) (x : Plane) : Plane :=
  (1/2:ℝ) • (x + vertex i)

theorem lipschitz_map (i : Fin 3) : LipschitzWith (1/2:ℝ≥0) (map i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [show ((1/2:ℝ≥0):ℝ) = 1/2 by norm_num, dist_eq_norm, dist_eq_norm]
  unfold map
  rw [← smul_sub, add_sub_add_right_eq_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]

/-- Applying a single source map sends each compact to the actual affine image. -/
def affineImage (i : Fin 3) (K : NonemptyCompacts Plane) : NonemptyCompacts Plane :=
  K.map (map i) (lipschitz_map i).continuous

theorem lipschitz_affineImage (i : Fin 3) : LipschitzWith (1/2:ℝ≥0) (affineImage i) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [NonemptyCompacts.dist_eq, NonemptyCompacts.dist_eq]
  change Metric.hausdorffDist (map i '' (s : Set Plane)) (map i '' (t : Set Plane)) ≤ _
  apply Metric.hausdorffDist_le_of_mem_dist (mul_nonneg (by positivity) Metric.hausdorffDist_nonneg)
  · rintro _ ⟨x,hxs,rfl⟩
    obtain ⟨y,hyt,he⟩ := t.isCompact.exists_infDist_eq_dist t.nonempty x
    exact ⟨map i y,mem_image_of_mem _ hyt,
      (lipschitz_map i).dist_le_mul x y |>.trans (mul_le_mul_of_nonneg_left
        (he.symm ▸ Metric.infDist_le_hausdorffDist_of_mem hxs
          (edist_ne_top s t)) (by positivity))⟩
  · rintro _ ⟨x,hxt,rfl⟩
    obtain ⟨y,hys,he⟩ := s.isCompact.exists_infDist_eq_dist s.nonempty x
    refine ⟨map i y,mem_image_of_mem _ hys,(lipschitz_map i).dist_le_mul x y |>.trans ?_⟩
    rw [← he, Metric.hausdorffDist_comm]
    exact mul_le_mul_of_nonneg_left (Metric.infDist_le_hausdorffDist_of_mem hxt
      (edist_ne_top t s)) (by positivity)

/-- The actual union of the three compact affine images. -/
def unionMaps (K : NonemptyCompacts Plane) : NonemptyCompacts Plane :=
  (affineImage 0 K ⊔ affineImage 1 K) ⊔ affineImage 2 K

theorem contracting_unionMaps : ContractingWith (1/2:ℝ≥0) unionMaps := by
  refine ⟨by norm_num, ?_⟩
  have h01 : LipschitzWith (1/2:ℝ≥0) (fun K ↦ affineImage 0 K ⊔ affineImage 1 K) := by
    simpa only [one_mul, max_self, Function.comp_def] using
      NonemptyCompacts.lipschitz_sup.comp ((lipschitz_affineImage 0).prodMk (lipschitz_affineImage 1))
  change LipschitzWith (1/2:ℝ≥0) (fun K ↦ (affineImage 0 K ⊔ affineImage 1 K) ⊔ affineImage 2 K)
  simpa only [one_mul, max_self, Function.comp_def] using
    NonemptyCompacts.lipschitz_sup.comp (h01.prodMk (lipschitz_affineImage 2))

/-- The canonical source compact is the fixed point in the actual Hausdorff metric. -/
def compact : NonemptyCompacts Plane := ContractingWith.fixedPoint unionMaps contracting_unionMaps

/-- The exact union relation for the original three source maps. -/
theorem fixed (K : NonemptyCompacts Plane) :
    (K : Set Plane) = (⋃ i : Fin 3, map i '' (K : Set Plane)) ↔ IsFixedPt unionMaps K := by
  have he : (unionMaps K : Set Plane) = ⋃ i : Fin 3, map i '' (K : Set Plane) := by
    change (map 0 '' (K : Set Plane) ∪ map 1 '' (K : Set Plane)) ∪ map 2 '' (K : Set Plane) = _
    ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro ((h | h) | h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
    · rintro ⟨i,hi⟩
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
  constructor
  · intro h
    exact NonemptyCompacts.ext (he.trans h.symm)
  · intro h
    exact (congrArg (fun L : NonemptyCompacts Plane ↦ (L : Set Plane)) h).symm.trans he

/-- Existence and uniqueness of the compact Euclidean gasket as a set. -/
theorem existsUnique_compact :
    ∃! K : Set Plane, K.Nonempty ∧ IsCompact K ∧ K = ⋃ i : Fin 3, map i '' K := by
  refine ⟨compact,⟨compact.nonempty,compact.isCompact,(fixed compact).mpr ?_⟩,?_⟩
  · exact contracting_unionMaps.fixedPoint_isFixedPt
  · intro A hA
    let K : NonemptyCompacts Plane := ⟨⟨A,hA.2.1⟩,hA.1⟩
    exact congrArg (fun L : NonemptyCompacts Plane ↦ (L : Set Plane))
      (contracting_unionMaps.fixedPoint_unique ((fixed K).mp hA.2.2))

end BCCK.GasketCompactSet
