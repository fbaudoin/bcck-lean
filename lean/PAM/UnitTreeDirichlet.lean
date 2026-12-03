module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! # Full-domain unit-network Dirichlet energy

Barlow, *Random Walks on Graphs*, §1.4 p.15, (1.15), defines the energy as
one half of the ordered-edge sum and `H²` as all finite-energy real potentials.
His §2.3 p.45, (2.14)/(VP1), and Definition 2.24 p.50 use that full domain,
not `ℓ²` potentials or the closure of compactly supported potentials. The
nonnegative extended sum here counts each unoriented unit edge once; the
ordered-sum normalization is established below. Divergent energy remains infinity.
-/

@[expose] public section
open scoped Classical BigOperators ENNReal
noncomputable section
namespace PAM.UnitTreeDirichlet
variable {V : Type*} (G : SimpleGraph V)

/-- Squared voltage difference, independent of an edge's orientation. -/
def edgeSquare (f : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y ↦ (f y - f x) ^ 2, fun _ _ ↦ by ring⟩

@[simp] theorem edgeSquare_mk (f : V → ℝ) (x y : V) :
    edgeSquare f s(x, y) = (f y - f x) ^ 2 := rfl

theorem edgeSquare_nonneg (f : V → ℝ) (e : Sym2 V) : 0 ≤ edgeSquare f e := by
  induction e using Sym2.inductionOn with
  | _ x y => exact sq_nonneg _

/-- Actual unit-edge energy; every unoriented edge is counted exactly once. -/
def energy (f : V → ℝ) : ℝ≥0∞ := ∑' e : G.edgeSet, ENNReal.ofReal (edgeSquare f e.val)

/-- The original half-oriented-pair expression, with divergent sums retained. -/
def orientedEnergy (f : V → ℝ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ * ∑' p : V × V,
    if G.Adj p.1 p.2 then ENNReal.ofReal ((f p.2 - f p.1) ^ 2) else 0

/-- Full finite-energy potential domain; no integrability of vertex values is required. -/
def FiniteEnergy (f : V → ℝ) : Prop := energy G f < ∞

/-- Actual Dirichlet conductance between the two prescribed point electrodes. -/
def conductance (x y : V) : ℝ≥0∞ :=
  ⨅ f : {f : V → ℝ // f x = 0 ∧ f y = 1}, energy G f.val

/-- Barlow's full-domain (free) point-pair resistance. -/
def resistance (x y : V) : ℝ≥0∞ := (conductance G x y)⁻¹

/-- The extended-energy infimum agrees exactly with Barlow's finite-energy admissible domain. -/
theorem conductance_eq_finiteEnergy (x y : V) :
    conductance G x y =
      ⨅ f : {f : V → ℝ // f x = 0 ∧ f y = 1 ∧ FiniteEnergy G f}, energy G f.val := by
  apply le_antisymm
  · apply le_iInf
    intro f
    exact iInf_le_of_le ⟨f.val, f.property.1, f.property.2.1⟩ le_rfl
  · apply le_iInf
    intro f
    by_cases hf : energy G f.val < ∞
    · exact iInf_le_of_le ⟨f.val, f.property.1, f.property.2, hf⟩ le_rfl
    · have he : energy G f.val = ∞ := eq_top_iff.mpr (le_of_not_gt hf)
      rw [he]
      exact le_top

/-- The voltage increments telescope along the actual oriented walk. -/
theorem walk_voltage_sum (f : V → ℝ) {x y : V} (p : G.Walk x y) :
    (p.darts.map (fun d ↦ f d.snd - f d.fst)).sum = f y - f x := by
  induction p with
  | nil => simp
  | cons h p ih => simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, ih]; ring

/-- Finite-path Cauchy--Schwarz, before comparison with the whole network's energy. -/
theorem walk_cauchy (f : V → ℝ) {x y : V} (p : G.Walk x y) :
    (f y - f x) ^ 2 ≤ (p.length : ℝ) * (p.edges.map (edgeSquare f)).sum := by
  let l := p.darts.map (fun d ↦ f d.snd - f d.fst)
  have h := Multiset.sq_sum_le_card_mul_sum_sq (l : Multiset ℝ)
  have hs : (p.edges.map (edgeSquare f)).sum = (l.map (fun t ↦ t ^ 2)).sum := by
    simp only [SimpleGraph.Walk.edges, List.map_map, l]
    apply congrArg List.sum
    apply List.map_congr_left
    intro d _
    rfl
  rw [hs, ← walk_voltage_sum G f p]
  simpa [l] using h

/-- Actual unoriented edges visited by a finite walk, as a finite set of network edges. -/
def pathEdges {x y : V} (p : G.Walk x y) : Finset G.edgeSet :=
  p.edges.toFinset.subtype (fun e ↦ e ∈ G.edgeSet)

@[simp] theorem mem_pathEdges {x y : V} (p : G.Walk x y) (e : G.edgeSet) :
    e ∈ pathEdges G p ↔ e.val ∈ p.edges := by simp [pathEdges]

theorem pathEdges_card {x y : V} (p : G.Walk x y) (hp : p.IsTrail) :
    (pathEdges G p).card = p.length := by
  rw [pathEdges, Finset.card_subtype]
  rw [Finset.filter_eq_self.mpr (fun e he ↦ p.edges_subset_edgeSet (List.mem_toFinset.mp he))]
  rw [List.toFinset_card_of_nodup hp.edges_nodup, SimpleGraph.Walk.length_edges]

theorem pathEdges_sum {x y : V} (p : G.Walk x y) (hp : p.IsTrail) (f : V → ℝ) :
    ∑ e ∈ pathEdges G p, edgeSquare f e.val = (p.edges.map (edgeSquare f)).sum := by
  rw [pathEdges, Finset.sum_subtype_of_mem _
    (fun e he ↦ p.edges_subset_edgeSet (List.mem_toFinset.mp he))]
  exact List.sum_toFinset _ hp.edges_nodup

/-- The genuine finite-path square-energy estimate uses the full nonnegative network sum. -/
theorem path_energy_bound (f : V → ℝ) {x y : V} (p : G.Walk x y) (hp : p.IsTrail) :
    ENNReal.ofReal ((f y - f x) ^ 2) ≤ (p.length : ℝ≥0∞) * energy G f := by
  have hc := walk_cauchy G f p
  rw [← pathEdges_sum G p hp f] at hc
  have h : ENNReal.ofReal ((f y - f x) ^ 2) ≤
      ENNReal.ofReal ((p.length : ℝ) * ∑ e ∈ pathEdges G p, edgeSquare f e.val) :=
    ENNReal.ofReal_le_ofReal hc
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ edgeSquare_nonneg f e.val)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sum_le_tsum (pathEdges G p)) zero_le)

/-- On each two-orientation fiber, the ordered contribution is twice the unit-edge contribution. -/
private theorem fiber_sum (f : V → ℝ) (e : Sym2 V) :
    (∑' p : {p : V × V // s(p.1, p.2) = e},
      if G.Adj p.val.1 p.val.2 then
        ENNReal.ofReal ((f p.val.2 - f p.val.1) ^ 2) else 0) =
      2 * if e ∈ G.edgeSet then ENNReal.ofReal (edgeSquare f e) else 0 := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hset : {p : V × V | s(p.1, p.2) = s(a, b)} =
        (({(a, b), (b, a)} : Finset (V × V)) : Set (V × V)) := by
      ext p
      simp only [Sym2.eq_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      aesop
    change (∑' p : {p : V × V | s(p.1, p.2) = s(a, b)}, _) = _
    rw [tsum_subtype (s := {p : V × V | s(p.1, p.2) = s(a, b)})
      (f := fun p : V × V ↦ if G.Adj p.1 p.2 then
        ENNReal.ofReal ((f p.2 - f p.1) ^ 2) else 0), hset]
    rw [← sum_eq_tsum_indicator]
    by_cases hab : a = b
    · subst b
      simp
    · have hpair : (a, b) ≠ (b, a) := by intro h; exact hab (congrArg Prod.fst h)
      simp only [Finset.sum_pair hpair, SimpleGraph.mem_edgeSet, edgeSquare_mk]
      by_cases he : G.Adj a b
      · simp [he, G.adj_comm, show (f a - f b) ^ 2 = (f b - f a) ^ 2 by ring, two_mul]
      · simp [he, G.adj_comm]

/-- Exact agreement with Barlow's one-half ordered-edge normalization, also at infinite energy. -/
theorem energy_eq_orientedEnergy (f : V → ℝ) : energy G f = orientedEnergy G f := by
  have h := tsum_fiberwise
    (fun p : V × V ↦ if G.Adj p.1 p.2 then ENNReal.ofReal ((f p.2 - f p.1) ^ 2) else 0)
    (fun p : V × V ↦ s(p.1, p.2))
  change (∑' e : Sym2 V, ∑' p : {p : V × V // s(p.1, p.2) = e},
    if G.Adj p.val.1 p.val.2 then ENNReal.ofReal ((f p.val.2 - f p.val.1) ^ 2) else 0) = _ at h
  simp_rw [fiber_sum] at h
  rw [ENNReal.tsum_mul_left] at h
  have he : (∑' e : Sym2 V,
      if e ∈ G.edgeSet then ENNReal.ofReal (edgeSquare f e) else 0) = energy G f := by
    simpa only [Set.indicator_apply, energy] using
      (tsum_subtype (s := G.edgeSet) (f := fun e ↦ ENNReal.ofReal (edgeSquare f e))).symm
  rw [he] at h
  rw [orientedEnergy, ← h, ← mul_assoc]
  simp [ENNReal.inv_mul_cancel]


/-- Voltage across the cut obtained by deleting one edge, constant on each component. -/
def cutVoltage (x : V) (e : Sym2 V) (v : V) : ℝ :=
  if (G.deleteEdges {e}).Reachable x v then 0 else 1

@[simp] theorem cutVoltage_self (x : V) (e : Sym2 V) : cutVoltage G x e x = 0 := by
  simp [cutVoltage]

/-- A cut voltage is unchanged across any edge other than the deleted edge. -/
theorem cutVoltage_eq_of_adj {x u v : V} {e : Sym2 V}
    (huv : G.Adj u v) (hne : s(u, v) ≠ e) :
    cutVoltage G x e u = cutVoltage G x e v := by
  have ha : (G.deleteEdges {e}).Adj u v := by
    exact SimpleGraph.deleteEdges_adj.mpr ⟨huv, by simpa using hne⟩
  have hr : (G.deleteEdges {e}).Reachable x u ↔ (G.deleteEdges {e}).Reachable x v :=
    ⟨fun h ↦ h.trans ha.reachable, fun h ↦ h.trans ha.symm.reachable⟩
  simp only [cutVoltage, hr]

/-- A single cut voltage has squared jump at most one. -/
theorem cutVoltage_square_le (x : V) (e : Sym2 V) (u v : V) :
    (cutVoltage G x e v - cutVoltage G x e u) ^ 2 ≤ 1 := by
  unfold cutVoltage
  split_ifs <;> norm_num

/-- In a forest, deleting an edge on a simple path separates its endpoints. -/
theorem not_reachable_delete_path_edge (hG : G.IsAcyclic) {x y : V}
    (p : G.Walk x y) (hp : p.IsPath) {e : Sym2 V} (he : e ∈ p.edges) :
    ¬ (G.deleteEdges {e}).Reachable x y := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    intro hr
    obtain ⟨q, hq⟩ := SimpleGraph.reachable_deleteEdges_iff_exists_walk.mp hr
    have hsame : (⟨p, hp⟩ : G.Path x y) = q.toPath :=
      (hG.subsingleton_path x y).elim _ _
    have hpq : p = q.toPath.val := congrArg Subtype.val hsame
    exact hq (q.edges_toPath_subset_edges (hpq ▸ he))

/-- The path's cut voltages sum to its length at the far electrode. -/
def pathVoltage {x y : V} (p : G.Walk x y) (v : V) : ℝ :=
  ∑ e ∈ pathEdges G p, cutVoltage G x e.val v

@[simp] theorem pathVoltage_start {x y : V} (p : G.Walk x y) :
    pathVoltage G p x = 0 := by simp [pathVoltage]

theorem pathVoltage_end (hG : G.IsAcyclic) {x y : V} (p : G.Walk x y)
    (hp : p.IsPath) : pathVoltage G p y = p.length := by
  have he (e : G.edgeSet) (he : e ∈ pathEdges G p) : cutVoltage G x e.val y = 1 := by
    simp [cutVoltage, not_reachable_delete_path_edge G hG p hp ((mem_pathEdges G p e).mp he)]
  simp only [pathVoltage, Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul,
    mul_one, pathEdges_card G p hp.isTrail]

/-- Only the actual finite path edges can carry voltage jumps. -/
theorem pathVoltage_edge_square_le {x y : V} (p : G.Walk x y) (e : G.edgeSet) :
    ENNReal.ofReal (edgeSquare (pathVoltage G p) e.val) ≤
      (pathEdges G p : Set G.edgeSet).indicator (fun _ ↦ (1 : ℝ≥0∞)) e := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    have huv : G.Adj u v := he
    let e : G.edgeSet := ⟨s(u, v), he⟩
    change ENNReal.ofReal (edgeSquare (pathVoltage G p) e.val) ≤
      (pathEdges G p : Set G.edgeSet).indicator (fun _ ↦ (1 : ℝ≥0∞)) e
    have hdiff : pathVoltage G p v - pathVoltage G p u =
        ∑ a ∈ pathEdges G p, (cutVoltage G x a.val v - cutVoltage G x a.val u) :=
      by simp only [pathVoltage, Finset.sum_sub_distrib]
    have hzero (a : G.edgeSet) (hne : a ≠ e) :
        cutVoltage G x a.val v - cutVoltage G x a.val u = 0 := by
      apply sub_eq_zero.mpr
      exact (cutVoltage_eq_of_adj G huv (by
        intro h
        apply hne
        exact Subtype.ext h.symm)).symm
    by_cases he : e ∈ pathEdges G p
    · rw [Set.indicator_of_mem he, edgeSquare_mk, hdiff, Finset.sum_eq_single e]
      · simpa only [ENNReal.ofReal_one] using
          ENNReal.ofReal_le_ofReal (cutVoltage_square_le G x e.val u v)
      · intro a _ hne
        exact hzero a hne
      · exact fun h ↦ (h he).elim
    · have hz : ∑ a ∈ pathEdges G p,
          (cutVoltage G x a.val v - cutVoltage G x a.val u) = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        exact hzero a (fun h ↦ he (h ▸ ha))
      rw [Set.indicator_of_notMem he, edgeSquare_mk, hdiff, hz]
      simp

/-- The full infinite-network energy of the path potential is at most its length. -/
theorem energy_pathVoltage_le {x y : V} (p : G.Walk x y) (hp : p.IsTrail) :
    energy G (pathVoltage G p) ≤ (p.length : ℝ≥0∞) := by
  calc
    _ ≤ ∑' e : G.edgeSet,
        (pathEdges G p : Set G.edgeSet).indicator (fun _ ↦ (1 : ℝ≥0∞)) e :=
      tsum_le_tsum (pathVoltage_edge_square_le G p)
    _ = _ := by rw [← sum_eq_tsum_indicator]; simp [pathEdges_card G p hp]

/-- Scaling a voltage scales its actual extended energy quadratically, even at infinity. -/
theorem energy_mul (c : ℝ) (f : V → ℝ) :
    energy G (fun v ↦ c * f v) = ENNReal.ofReal (c ^ 2) * energy G f := by
  have he (e : Sym2 V) : edgeSquare (fun v ↦ c * f v) e = c ^ 2 * edgeSquare f e := by
    induction e using Sym2.inductionOn with
    | _ u v => simp only [edgeSquare_mk]; ring
  simp only [energy, he, ENNReal.ofReal_mul (sq_nonneg c), ENNReal.tsum_mul_left]

/-- Finite simple paths give the conductance lower bound in the entire potential domain. -/
theorem inv_length_le_conductance {x y : V} (hxy : x ≠ y)
    (p : G.Walk x y) (hp : p.IsTrail) :
    (p.length : ℝ≥0∞)⁻¹ ≤ conductance G x y := by
  have hn : p.length ≠ 0 := fun h ↦ hxy (p.eq_of_length_eq_zero h)
  apply le_iInf
  intro f
  apply (ENNReal.inv_le_iff_le_mul (fun _ ↦ by exact_mod_cast hn) (by simp)).mpr
  simpa only [f.property.1, f.property.2, sub_zero, one_pow, ENNReal.ofReal_one] using
    path_energy_bound G f.val p hp


/-- The path-cut potential normalized to a unit voltage across the electrodes. -/
def unitPathVoltage {x y : V} (p : G.Walk x y) (v : V) : ℝ :=
  (p.length : ℝ)⁻¹ * pathVoltage G p v

@[simp] theorem unitPathVoltage_start {x y : V} (p : G.Walk x y) :
    unitPathVoltage G p x = 0 := by simp [unitPathVoltage]

theorem unitPathVoltage_end (hG : G.IsAcyclic) {x y : V} (hxy : x ≠ y)
    (p : G.Walk x y) (hp : p.IsPath) : unitPathVoltage G p y = 1 := by
  have hn : (p.length : ℝ) ≠ 0 := by
    exact_mod_cast (show p.length ≠ 0 from fun h ↦ hxy (p.eq_of_length_eq_zero h))
  simp only [unitPathVoltage, pathVoltage_end G hG p hp, inv_mul_cancel₀ hn]

/-- Its full-network energy has the exact reciprocal-path-length upper bound. -/
theorem energy_unitPathVoltage_le {x y : V} (hxy : x ≠ y)
    (p : G.Walk x y) (hp : p.IsPath) :
    energy G (unitPathVoltage G p) ≤ (p.length : ℝ≥0∞)⁻¹ := by
  have hn : p.length ≠ 0 := fun h ↦ hxy (p.eq_of_length_eq_zero h)
  have hnR : 0 < (p.length : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hnE : (p.length : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
  change energy G (fun v ↦ (p.length : ℝ)⁻¹ * pathVoltage G p v) ≤
    (p.length : ℝ≥0∞)⁻¹
  rw [energy_mul, ENNReal.ofReal_pow (inv_nonneg.mpr hnR.le),
    ENNReal.ofReal_inv_of_pos hnR, ENNReal.ofReal_natCast]
  calc
    _ ≤ ((p.length : ℝ≥0∞)⁻¹) ^ 2 * p.length :=
      mul_le_mul_of_nonneg_left (energy_pathVoltage_le G p hp.isTrail) zero_le
    _ = _ := by
      rw [pow_two, mul_assoc, ENNReal.inv_mul_cancel hnE (by simp), mul_one]

/-- The trial belongs to Barlow's full finite-energy domain on the infinite network. -/
theorem unitPathVoltage_finiteEnergy {x y : V} (hxy : x ≠ y)
    (p : G.Walk x y) (hp : p.IsPath) : FiniteEnergy G (unitPathVoltage G p) := by
  have hn : p.length ≠ 0 := fun h ↦ hxy (p.eq_of_length_eq_zero h)
  exact lt_of_le_of_lt (energy_unitPathVoltage_le G hxy p hp) (by
    apply ENNReal.inv_lt_top.mpr
    exact_mod_cast Nat.pos_of_ne_zero hn)

/-- The full-domain unit-network Dirichlet infimum is the reciprocal simple-path length. -/
theorem conductance_eq_inv_length (hG : G.IsAcyclic) {x y : V} (hxy : x ≠ y)
    (p : G.Walk x y) (hp : p.IsPath) : conductance G x y = (p.length : ℝ≥0∞)⁻¹ := by
  apply le_antisymm
  · exact (iInf_le_of_le
      (⟨unitPathVoltage G p, unitPathVoltage_start G p,
        unitPathVoltage_end G hG hxy p hp⟩ : {f : V → ℝ // f x = 0 ∧ f y = 1})
      le_rfl).trans (energy_unitPathVoltage_le G hxy p hp)
  · exact inv_length_le_conductance G hxy p hp.isTrail

@[simp] theorem resistance_self (x : V) : resistance G x x = 0 := by
  have : IsEmpty {f : V → ℝ // f x = 0 ∧ f x = 1} :=
    ⟨fun f ↦ zero_ne_one (f.property.1.symm.trans f.property.2)⟩
  simp [resistance, conductance]

/-- Every simple path in an arbitrary infinite unit forest has resistance equal to its length. -/
theorem resistance_eq_length (hG : G.IsAcyclic) {x y : V}
    (p : G.Walk x y) (hp : p.IsPath) : resistance G x y = p.length := by
  by_cases hxy : x = y
  · subst y
    have hn : p.length = 0 := by
      have he : (⟨p, hp⟩ : G.Path x x) = ⟨.nil, SimpleGraph.Walk.IsPath.nil⟩ :=
        (hG.subsingleton_path x x).elim _ _
      exact congrArg (fun q : G.Path x x ↦ q.val.length) he
    simp [hn]
  · rw [resistance, conductance_eq_inv_length G hG hxy p hp, inv_inv]

/-- Free point-pair resistance equals graph distance on each connected component of a forest. -/
theorem resistance_eq_dist_of_reachable (hG : G.IsAcyclic) {x y : V}
    (hxy : G.Reachable x y) : resistance G x y = (G.dist x y : ℝ≥0∞) := by
  obtain ⟨p, hp, hlen⟩ := hxy.exists_path_of_dist
  rw [resistance_eq_length G hG p hp, hlen]

/-- Barlow's actual full-domain resistance on a unit tree is its original graph metric. -/
theorem resistance_eq_dist (hG : G.IsTree) (x y : V) :
    resistance G x y = (G.dist x y : ℝ≥0∞) :=
  resistance_eq_dist_of_reachable G hG.isAcyclic (hG.connected x y)

end PAM.UnitTreeDirichlet
