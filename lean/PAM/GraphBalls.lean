module

public import PAM.GraphHeatPositive
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-! # Finite physical graph balls

Distance uses the simple graph of positive nonloop conductances. Its closed
balls are constructed from the original finite rows. Loops remain in the
transition law and cause no change in distance.
-/

@[expose] public section

open scoped Classical BigOperators

noncomputable section

namespace PAM.GraphBalls

variable {V : Type*} (G : LocallyFiniteGraph.WeightedGraph V)

/-- The original positive-conductance graph with loops removed for distance. -/
def graph : SimpleGraph V where
  Adj x y := x ≠ y ∧ 0 < G.conductance x y
  symm := ⟨fun {x y} h ↦ ⟨h.1.symm, by simpa only [G.symmetric y x] using h.2⟩⟩
  loopless := ⟨fun x h ↦ h.1 rfl⟩

/-- The shortest nonloop path distance; disconnected pairs use Mathlib's zero value.
All distance-ball identifications below retain reachability explicitly. -/
def distance (x y : V) : ℕ := (graph G).dist x y

/-- The finite closed ball obtained by repeatedly adjoining original neighbors. -/
def ball (x : V) : ℕ → Finset V
  | 0 => {x}
  | n + 1 => G.halo (ball x n)

/-- Closed graph balls grow with the integer radius. -/
theorem ball_mono (x : V) : Monotone (ball G x) := by
  apply monotone_nat_of_le_succ
  intro n
  exact G.subset_halo _

/-- The center belongs to every closed ball. -/
theorem center_mem (x : V) (n : ℕ) : x ∈ ball G x n :=
  ball_mono G x (Nat.zero_le n) (by simp [ball])

/-- A positive conductance adds at most one to the radius, including a loop. -/
theorem step_mem {x y z : V} {n : ℕ} (hy : y ∈ ball G x n)
    (hyz : 0 < G.conductance y z) : z ∈ ball G x (n + 1) := by
  exact G.neighbors_subset_halo hy ((G.mem_neighbors y z).mpr (ne_of_gt hyz))

/-- Every vertex in a constructed ball has extended graph distance at most its radius. -/
theorem edist_le_of_mem {x y : V} {n : ℕ} (hy : y ∈ ball G x n) :
    (graph G).edist x y ≤ n := by
  induction n generalizing y with
  | zero =>
    have he : y = x := by simpa [ball] using hy
    subst y
    simp
  | succ n ih =>
    rcases Finset.mem_union.mp hy with hy | hy
    · exact (ih hy).trans (by exact_mod_cast Nat.le_succ n)
    · obtain ⟨z, hz, hzy⟩ := Finset.mem_biUnion.mp hy
      have hp : 0 < G.conductance z y := lt_of_le_of_ne (G.nonneg z y)
        (Ne.symm ((G.mem_neighbors z y).mp hzy))
      have hd : (graph G).edist z y ≤ 1 := by
        apply SimpleGraph.edist_le_one_iff_adj_or_eq.mpr
        by_cases he : z = y
        · exact Or.inr he
        · exact Or.inl ⟨he, hp⟩
      calc
        (graph G).edist x y ≤ (graph G).edist x z + (graph G).edist z y :=
          (graph G).edist_triangle
        _ ≤ (n : ℕ∞) + 1 := add_le_add (ih hz) hd
        _ = ((n + 1 : ℕ) : ℕ∞) := by simp

/-- A finite simple-graph walk ends in the constructed ball of its length. -/
theorem walk_mem {x y : V} (w : (graph G).Walk x y) : y ∈ ball G x w.length := by
  induction w using SimpleGraph.Walk.concatRec with
  | Hnil => simp [ball]
  | @Hconcat x z y w h ih =>
    simpa using step_mem G ih h.2

/-- The constructed balls are exactly the closed balls in the extended graph metric. -/
theorem mem_ball_iff_edist {x y : V} {n : ℕ} :
    y ∈ ball G x n ↔ (graph G).edist x y ≤ n := by
  refine ⟨edist_le_of_mem G, fun h ↦ ?_⟩
  have hne : (graph G).edist x y ≠ ⊤ := ne_top_of_le_ne_top (by simp) h
  obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
  have hl : w.length ≤ n := by exact_mod_cast hw ▸ h
  exact ball_mono G x hl (walk_mem G w)

/-- Original conductance reachability agrees with reachability in the distance graph. -/
theorem reachable_iff (x y : V) :
    GraphHeatPositive.Reachable G x y ↔ (graph G).Reachable x y := by
  rw [GraphHeatPositive.reachable_iff_loopless, SimpleGraph.reachable_iff_reflTransGen]
  rfl

/-- Under original connectedness the distance has no disconnected junk values. -/
theorem mem_ball_iff_distance (hc : GraphHeatPositive.Connected G) (x y : V) (n : ℕ) :
    y ∈ ball G x n ↔ distance G x y ≤ n := by
  rw [mem_ball_iff_edist, ← ((reachable_iff G x y).mp (hc x y)).coe_dist_eq_edist]
  exact_mod_cast Iff.rfl

/-- Every supported discrete trajectory stays within its step count. -/
theorem trajectory_mem (x : V) (w : ℕ → V) (h0 : w 0 = x)
    (hs : ∀ n, 0 < G.conductance (w n) (w (n + 1))) (n : ℕ) :
    w n ∈ ball G x n := by
  induction n with
  | zero => simp [h0, ball]
  | succ n ih => exact step_mem G ih (hs n)

/-- The original closed ball of a nonnegative real radius, as a finite set. -/
def realBall (x : V) (R : ℝ) : Finset V := ball G x ⌊R⌋₊

/-- Real-radius balls agree exactly with the manuscript's closed distance balls. -/
theorem mem_realBall_iff (hc : GraphHeatPositive.Connected G) (x y : V)
    (R : ℝ) (hR : 0 ≤ R) :
    y ∈ realBall G x R ↔ (distance G x y : ℝ) ≤ R := by
  rw [realBall, mem_ball_iff_distance G hc, Nat.le_floor_iff hR]

/-- The physical volume uses the full original vertex masses. -/
def volume (x : V) (R : ℝ) : ℝ := ∑ y ∈ realBall G x R, G.mass y

/-- Original uniform polynomial volume growth, expressed for the constructed balls. -/
def PolynomialVolume (C D : ℝ) : Prop :=
  ∀ (x : V) (R : ℝ), 0 ≤ R → volume G x R ≤ C * (1 + R) ^ D

/-- Positive physical mass forces the volume-growth constant to be positive. -/
theorem polynomial_constant_pos {C D : ℝ} (hv : PolynomialVolume G C D) (x : V) : 0 < C := by
  have h := hv x 0 le_rfl
  have hm : G.mass x ≤ volume G x 0 := by
    apply Finset.single_le_sum (fun y _ ↦ (G.mass_pos y).le)
    exact center_mem G x _
  have hC : G.mass x ≤ C := by simpa using hm.trans h
  exact (G.mass_pos x).trans_le hC

end PAM.GraphBalls
