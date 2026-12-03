module

public import PAM.GasketFiniteResistance
public import PAM.UnitNetworkEnergyEmbedding
public import PAM.GraphBalls

/-! # Actual finite-stage energy inside the infinite gasket network

The finite-stage vertices and unit edges embed into the original infinite
network. Full energy dominates their physical finite energy, even when the
original potential has infinite energy. No global resistance scaling is assumed.
-/

@[expose] public section
open scoped Classical BigOperators ENNReal
noncomputable section
namespace PAM.GasketInfiniteEnergy
open GasketFiniteCells GasketHarmonicExtension GasketResistanceRenormalization

/-- The actual unit-edge simple graph on the finite original gasket stage. -/
def stageGraph (n : ℕ) : SimpleGraph (StageVertex n) where
  Adj x y := Edge n x.val y.val
  symm := ⟨fun {_x _y} h ↦ edge_symmetric h⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The literal vertex inclusion into the infinite graph. -/
def inclusion (n : ℕ) (x : StageVertex n) : InfiniteGasketGraph.Vertex :=
  InfiniteGasketGraph.ofStage n x.val x.property

theorem inclusion_injective (n : ℕ) : Function.Injective (inclusion n) := by
  intro x y h
  exact Subtype.ext (congrArg (fun z : InfiniteGasketGraph.Vertex ↦ z.val) h)

/-- Every original finite-stage edge is an actual infinite-network unit edge. -/
theorem inclusion_adj {n : ℕ} {x y : StageVertex n} (h : (stageGraph n).Adj x y) :
    (GraphBalls.graph InfiniteGasketGraph.graph).Adj (inclusion n x) (inclusion n y) := by
  refine ⟨?_, ?_⟩
  · intro he
    exact h.1 (congrArg (fun z : InfiniteGasketGraph.Vertex ↦ z.val) he)
  · exact (InfiniteGasketGraph.conductance_pos_iff _ _).mpr ⟨n, h⟩

/-- Actual finite-stage unit energy has exactly the original half ordered-edge normalization. -/
theorem stage_energy_eq (n : ℕ) (f : Point → ℝ) :
    UnitTreeDirichlet.energy (stageGraph n) (fun x ↦ f x.val) =
      ENNReal.ofReal (orderedEnergy n f) := by
  rw [UnitTreeDirichlet.energy_eq_orientedEnergy]
  unfold UnitTreeDirichlet.orientedEnergy orderedEnergy
  change (2 : ℝ≥0∞)⁻¹ * (∑' p : StageVertex n × StageVertex n,
    if Edge n p.1.val p.2.val then ENNReal.ofReal ((f p.2.val - f p.1.val) ^ 2) else 0) = _
  simp only [tsum_fintype, Fintype.sum_prod_type]
  have hs : (∑ x : StageVertex n, ∑ y : StageVertex n,
      if Edge n x.val y.val then ENNReal.ofReal ((f y.val - f x.val) ^ 2) else 0) =
      ∑ x ∈ vertices n, ∑ y ∈ vertices n,
        if Edge n x y then ENNReal.ofReal ((f y - f x) ^ 2) else 0 := by
    trans ∑ x ∈ vertices n, ∑ y : StageVertex n,
      if Edge n x y.val then ENNReal.ofReal ((f y.val - f x) ^ 2) else 0
    · exact Finset.sum_coe_sort (vertices n) (fun x ↦ ∑ y : StageVertex n,
        if Edge n x y.val then ENNReal.ofReal ((f y.val - f x) ^ 2) else 0)
    · apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_coe_sort (vertices n) (fun y ↦
        if Edge n x y then ENNReal.ofReal ((f y - f x) ^ 2) else 0)
  rw [hs, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
  congr 1
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ Finset.sum_nonneg (fun y _ ↦ by
    split_ifs <;> positivity))]
  apply Finset.sum_congr rfl
  intro x _
  rw [ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ by split_ifs <;> positivity)]
  apply Finset.sum_congr rfl
  intro y _
  split_ifs <;> simp

/-- An arbitrary potential on the infinite original graph dominates every finite-stage pullback. -/
theorem stage_energy_le (n : ℕ) (f : InfiniteGasketGraph.Vertex → ℝ) :
    UnitTreeDirichlet.energy (stageGraph n) (f ∘ inclusion n) ≤
      UnitTreeDirichlet.energy (GraphBalls.graph InfiniteGasketGraph.graph) f :=
  UnitNetworkEnergyEmbedding.energy_le _ _ (inclusion n) (inclusion_injective n)
    (fun h ↦ inclusion_adj h) f

/-- A point function representing the actual infinite potential, without restricting its domain. -/
def pointVersion (f : InfiniteGasketGraph.Vertex → ℝ) (x : Point) : ℝ :=
  if h : InfiniteGasketGraph.IsVertex x then f ⟨x, h⟩ else 0

/-- On each actual stage vertex, the point version keeps the original infinite value. -/
theorem pointVersion_inclusion (n : ℕ) (f : InfiniteGasketGraph.Vertex → ℝ)
    (x : StageVertex n) : pointVersion f x.val = f (inclusion n x) := by
  simp only [pointVersion, dite_eq_left (show InfiniteGasketGraph.IsVertex x.val from ⟨n, x.property⟩)]
  rfl

/-- The physical real finite-stage energy of every infinite potential is bounded by its full energy. -/
theorem orderedEnergy_le (n : ℕ) (f : InfiniteGasketGraph.Vertex → ℝ) :
    ENNReal.ofReal (orderedEnergy n (pointVersion f)) ≤
      UnitTreeDirichlet.energy (GraphBalls.graph InfiniteGasketGraph.graph) f := by
  rw [← stage_energy_eq]
  have he : (fun x : StageVertex n ↦ pointVersion f x.val) = f ∘ inclusion n :=
    funext (pointVersion_inclusion n f)
  rw [he]
  exact stage_energy_le n f

/-- The actual infinite energy dominates the sharp original two-corner stage energy. -/
theorem corner_energy_lower (n : ℕ) (f : InfiniteGasketGraph.Vertex → ℝ) :
    ENNReal.ofReal ((3 / 2 : ℝ) * (3 / 5 : ℝ) ^ n *
      (f InfiniteGasketGraph.origin - f (InfiniteGasketGraph.extreme n)) ^ 2) ≤
      UnitTreeDirichlet.energy (GraphBalls.graph InfiniteGasketGraph.graph) f := by
  have h₀ : pointVersion f 0 = f InfiniteGasketGraph.origin := by
    exact pointVersion_inclusion n f ⟨0, zero_mem_vertices n⟩
  have h₁ : pointVersion f ((2 ^ n : ℤ) • e₁) = f (InfiniteGasketGraph.extreme n) :=
    pointVersion_inclusion n f ⟨_, (extreme_vertices n).1⟩
  have h := GasketFiniteResistance.energy_lower n _ _ (pointVersion f) rfl rfl
  rw [h₀, h₁] at h
  exact (ENNReal.ofReal_le_ofReal h).trans (orderedEnergy_le n f)

/-- Additional infinite edges cannot decrease the genuine corner conductance. -/
theorem corner_conductance_lower (n : ℕ) :
    ENNReal.ofReal ((3 / 2 : ℝ) * (3 / 5 : ℝ) ^ n) ≤
      UnitTreeDirichlet.conductance (GraphBalls.graph InfiniteGasketGraph.graph)
        InfiniteGasketGraph.origin (InfiniteGasketGraph.extreme n) := by
  apply le_iInf
  intro f
  simpa only [f.property.1, f.property.2, zero_sub, neg_sq, one_pow, mul_one] using
    corner_energy_lower n f.val

/-- The full free-domain resistance between the actual original stage corners
has the sharp upper bound. -/
theorem corner_resistance_upper (n : ℕ) :
    UnitTreeDirichlet.resistance (GraphBalls.graph InfiniteGasketGraph.graph)
      InfiniteGasketGraph.origin (InfiniteGasketGraph.extreme n) ≤
        ENNReal.ofReal ((2 / 3 : ℝ) * (5 / 3 : ℝ) ^ n) := by
  unfold UnitTreeDirichlet.resistance
  calc
    _ ≤ (ENNReal.ofReal ((3 / 2 : ℝ) * (3 / 5 : ℝ) ^ n))⁻¹ :=
      ENNReal.inv_le_inv.mpr (corner_conductance_lower n)
    _ = _ := by
      rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
      congr 1
      rw [mul_inv, ← inv_pow]
      norm_num

end PAM.GasketInfiniteEnergy
