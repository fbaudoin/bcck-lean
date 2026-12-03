module
public import BCCK.GasketAddresses
public import Mathlib.Topology.Path
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! # Actual recursively contracted polygonal paths in the compact gasket -/
@[expose] public section
open Set Filter Function
open scoped Topology NNReal
noncomputable section
namespace BCCK.GasketApproximatePaths
open GasketCompactSet GasketAddresses

/-- The original zero vertex as an actual point of the compact set. -/
def root : Compact := ⟨vertex 0,GasketEdges.vertex_mem 0⟩

def cell (i : Fin 3) (x : Compact) : Compact :=
  ⟨GasketCompactSet.map i x.val,GasketEdges.map_mem i x.property⟩

theorem lipschitz_cell (i : Fin 3) : LipschitzWith (1/2:ℝ≥0) (cell i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact (GasketCompactSet.lipschitz_map i).dist_le_mul x.val y.val

/-- The first half of a genuine original straight edge. -/
def firstEdge (i : Fin 3) : Path root (cell i root) where
  toFun t := ⟨GasketEdges.point 0 i ((t:ℝ)/2),GasketEdges.edge_mem 0 i
    ⟨by linarith [t.property.1],by linarith [t.property.2]⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold GasketEdges.point
    fun_prop
  source' := by
    apply Subtype.ext
    simp [GasketEdges.point,root]
  target' := by
    apply Subtype.ext
    change GasketEdges.point 0 i (1/2) = GasketCompactSet.map i (vertex 0)
    unfold GasketEdges.point GasketCompactSet.map
    module

def endpoint : ℕ → Compact → Compact
  | 0,_ => root
  | n+1,x => cell (label x) (endpoint n (tail x))

/-- Every polygon is made of actual compact-gasket edges, not ambient shortcuts. -/
def path : (n : ℕ) → (x : Compact) → Path root (endpoint n x)
  | 0,_ => Path.refl root
  | n+1,x => (firstEdge (label x)).trans
      ((path n (tail x)).map (lipschitz_cell (label x)).continuous)

theorem endpoint_error (x : Compact) (n : ℕ) :
    dist (endpoint n x) x ≤ (1/2:ℝ)^n * Metric.diam (compact : Set Plane) := by
  induction n generalizing x with
  | zero =>
    change dist (vertex 0) x.val ≤ (1/2:ℝ)^0 * Metric.diam (compact : Set Plane)
    simpa only [pow_zero,one_mul] using Metric.dist_le_diam_of_mem compact.isCompact.isBounded
      (GasketEdges.vertex_mem 0) x.property
  | succ n ih =>
    have hx : cell (label x) (tail x) = x := Subtype.ext (label_tail x)
    change dist (cell (label x) (endpoint n (tail x))) x ≤ _
    conv_lhs => rhs; rw [← hx]
    have h := ((lipschitz_cell (label x)).dist_le_mul (endpoint n (tail x)) (tail x)).trans
      (mul_le_mul_of_nonneg_left (ih (tail x)) (by positivity : (0:ℝ) ≤ 1/2))
    calc
      _ ≤ (1/2:ℝ) * ((1/2:ℝ)^n * Metric.diam (compact : Set Plane)) := h
      _ = _ := by rw [pow_succ]; ring

theorem endpoint_tendsto (x : Compact) : Tendsto (fun n ↦ endpoint n x) atTop (𝓝 x) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).mul_const (Metric.diam (compact : Set Plane))
  rw [zero_mul] at h
  exact squeeze_zero (fun _ ↦ dist_nonneg) (endpoint_error x) h

/-- One more address edge changes the entire polygon by a geometric uniform bound. -/
theorem path_step (n : ℕ) (x : Compact) (t : unitInterval) :
    dist (path (n+1) x t) (path n x t) ≤
      (1/2:ℝ)^n * Metric.diam (compact : Set Plane) := by
  induction n generalizing x t with
  | zero =>
    change dist ((path 1 x t).val) (vertex 0) ≤ _
    simpa only [pow_zero,one_mul] using Metric.dist_le_diam_of_mem
      compact.isCompact.isBounded (path 1 x t).property (GasketEdges.vertex_mem 0)
  | succ n ih =>
    change dist ((firstEdge (label x)).trans
      ((path (n+1) (tail x)).map (lipschitz_cell (label x)).continuous) t)
      ((firstEdge (label x)).trans
      ((path n (tail x)).map (lipschitz_cell (label x)).continuous) t) ≤ _
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs with ht
    · simp only [dist_self]
      positivity
    · let u : unitInterval := ⟨2*(t:ℝ)-1,by constructor <;> linarith [t.property.2]⟩
      change dist (cell (label x) (path (n+1) (tail x) u))
        (cell (label x) (path n (tail x) u)) ≤ _
      have h := ((lipschitz_cell (label x)).dist_le_mul
        (path (n+1) (tail x) u) (path n (tail x) u)).trans
        (mul_le_mul_of_nonneg_left (ih (tail x) u) (by positivity : (0:ℝ) ≤ 1/2))
      calc
        _ ≤ (1/2:ℝ) * ((1/2:ℝ)^n * Metric.diam (compact : Set Plane)) := h
        _ = _ := by rw [pow_succ]; ring

def curve (n : ℕ) (x : Compact) : C(unitInterval,Compact) := (path n x).toContinuousMap

/-- The actual original compact-valued polygons are uniformly Cauchy. -/
theorem curve_cauchy (x : Compact) : CauchySeq (fun n ↦ curve n x) := by
  apply cauchySeq_of_le_geometric (1/2:ℝ) (Metric.diam (compact : Set Plane)) (by norm_num)
  intro n
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  rw [dist_comm]
  exact (path_step n x t).trans_eq (mul_comm _ _)

local instance : IsClosed (compact : Set Plane) := compact.isCompact.isClosed
local instance : CompleteSpace Compact := inferInstance

/-- The actual uniform continuous-map limit of the contracted polygonal curves. -/
def limit (x : Compact) : C(unitInterval,Compact) :=
  (cauchySeq_tendsto_of_complete (curve_cauchy x)).choose

theorem curve_tendsto (x : Compact) : Tendsto (fun n ↦ curve n x) atTop (𝓝 (limit x)) :=
  (cauchySeq_tendsto_of_complete (curve_cauchy x)).choose_spec

theorem limit_source (x : Compact) : limit x 0 = root := by
  have h := (continuous_eval_const (0:unitInterval)).tendsto (limit x) |>.comp (curve_tendsto x)
  have h' : Tendsto (fun _ : ℕ ↦ root) atTop (𝓝 (limit x 0)) := by
    change Tendsto (fun n ↦ path n x 0) atTop (𝓝 (limit x 0)) at h
    simpa only [Path.source] using h
  exact tendsto_nhds_unique h' tendsto_const_nhds

theorem limit_target (x : Compact) : limit x 1 = x := by
  have h := (continuous_eval_const (1:unitInterval)).tendsto (limit x) |>.comp (curve_tendsto x)
  have h' : Tendsto (fun n ↦ endpoint n x) atTop (𝓝 (limit x 1)) := by
    change Tendsto (fun n ↦ path n x 1) atTop (𝓝 (limit x 1)) at h
    simpa only [Path.target] using h
  exact tendsto_nhds_unique h' (endpoint_tendsto x)

/-- An actual continuous compact-gasket path from the original zero vertex to each point. -/
def toPoint (x : Compact) : Path root x :=
  ⟨limit x,limit_source x,limit_target x⟩

end BCCK.GasketApproximatePaths
