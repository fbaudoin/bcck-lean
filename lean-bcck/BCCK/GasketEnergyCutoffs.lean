module
public import BCCK.GasketEnergyDensity
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Expanding bounded cutoffs with vanishing energy on the literal gasket -/

@[expose] public section
open Filter Function MeasureTheory
open Set hiding inclusion
open scoped ENNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketEnergyCutoffs
open GasketCompactSet GasketAddresses GasketDilationSpace GasketInfinitePaths
open GasketCellGluing GasketEnergyZeroExtension GasketEnergyDensity
open GasketContinuousEnergy

local notation "E" => GasketInfiniteEnergy.energy

/-- A continuous function supported in the original compact copy that is exactly one
near the origin, lies in the unit interval, and has finite energy. -/
theorem exists_cutoff :
    ∃ (φ : C(Space,ℝ)) (δ : ℝ), 0 < δ ∧ HasCompactSupport φ ∧ E φ < ∞ ∧
      (∀ x, φ x ∈ Icc 0 1) ∧ ∀ x, dist x zero < δ → φ x = 1 := by
  let b : Fin 3 → ℝ := fun j ↦ if j = 0 then 1 else 0
  have hb (j : Fin 3) : b j ∈ Icc (0:ℝ) 1 := by fin_cases j <;> simp [b]
  obtain ⟨v,hbdy,hv,he⟩ := GasketCompactHarmonic.exists_minimizer b 0 1 hb
  let w : BoundaryZero := ⟨v,⟨(hbdy 1).trans (by simp [b]),(hbdy 2).trans (by simp [b])⟩⟩
  let u : Space → ℝ := byZero w
  have hcu : Continuous u := continuous_byZero w
  have hsu : HasCompactSupport u := compactSupport_byZero w
  have heu : E u < ∞ := by
    change E (byZero w) < ∞
    rw [energy_byZero]
    exact he ▸ ENNReal.ofReal_lt_top
  have h0 : u zero = 1 := by
    change byZero w (inclusion (corner 0)) = 1
    rw [byZero_inclusion]
    exact (hbdy 0).trans (by simp [b])
  have hrange (x : Space) : u x ∈ Icc (0:ℝ) 1 := by
    by_cases hx : x ∈ range inclusion
    · obtain ⟨y,rfl⟩ := hx
      change byZero w (inclusion y) ∈ Icc (0:ℝ) 1
      rw [byZero_inclusion]
      exact hv y
    · change byZero w x ∈ Icc (0:ℝ) 1
      rw [byZero_outside w x hx]
      exact ⟨le_rfl,zero_le_one⟩
  let χ : ℝ → ℝ := fun t ↦ min t 1
  have hχ : LipschitzWith 1 χ := LipschitzWith.id.min_const 1
  have hcon (a b : ℝ) : |χ a-χ b| ≤ |a-b| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hχ.dist_le_mul a b
  let φ : C(Space,ℝ) := ⟨χ ∘ ((2:ℝ) • u), hχ.continuous.comp (hcu.const_smul 2)⟩
  have hφs : HasCompactSupport φ := by
    apply HasCompactSupport.of_support_subset_isCompact hsu
    intro x hx
    apply subset_closure
    by_contra h
    apply hx
    change min (2*u x) 1 = 0
    have hz : u x = 0 := Function.notMem_support.mp h
    simp [hz]
  have hφE : E φ < ∞ := by
    apply (GasketInfiniteEnergy.energy_contraction χ hcon ((2:ℝ) • u)).trans_lt
    rw [GasketInfiniteEnergyQuadratic.energy_smul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top heu
  have hopen : IsOpen {x : Space | 1/2 < u x} := isOpen_lt continuous_const hcu
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hopen zero (by simpa only [mem_ofPred_eq,h0] using
    (show (1/2:ℝ) < 1 by norm_num))
  refine ⟨φ,δ,hδ,hφs,hφE,fun x ↦ ?_,fun x hx ↦ ?_⟩
  · exact ⟨le_min (mul_nonneg (by norm_num) (hrange x).1) zero_le_one,min_le_right _ _⟩
  · change min (2*u x) 1 = 1
    have h := hball hx
    change 1/2 < u x at h
    exact min_eq_right (by linarith)

/-- Expanding a fixed cutoff keeps its range in the unit interval, eventually equals
one at every point and has energy exactly decaying by (3/5)^n. -/
theorem exists_expanding_cutoffs :
    ∃ (φ : ℕ → C(Space,ℝ)) (C : ℝ≥0∞), C < ∞ ∧
      (∀ n, HasCompactSupport (φ n)) ∧ (∀ n x, φ n x ∈ Icc 0 1) ∧
      (∀ x, ∀ᶠ n in atTop, φ n x = 1) ∧
      (∀ n, E (φ n) = ENNReal.ofReal ((3/5:ℝ)^n) * C) := by
  obtain ⟨f,δ,hδ,hfs,hfE,hfR,hf1⟩ := exists_cutoff
  let φ : ℕ → C(Space,ℝ) := fun n ↦ ⟨f ∘ dilation (-(n:ℤ)),
    f.continuous.comp (lipschitz_dilation (-(n:ℤ))).continuous⟩
  refine ⟨φ,E f,hfE,?_,fun n x ↦ hfR _,?_,?_⟩
  · intro n
    have hc := hfs.image (lipschitz_dilation (n:ℤ)).continuous
    apply HasCompactSupport.of_support_subset_isCompact hc
    intro x hx
    refine ⟨dilation (-(n:ℤ)) x,subset_closure hx,?_⟩
    simpa only [neg_neg] using dilation_inverse (-(n:ℤ)) x
  · intro x
    have h : Tendsto (fun n : ℕ ↦ (1/2:ℝ)^n*dist x zero) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)).mul_const (dist x zero)
    filter_upwards [h.eventually (gt_mem_nhds hδ)] with n hn
    apply hf1
    rw [← dilation_zero (-(n:ℤ)),dist_dilation,zpow_neg,zpow_natCast,← inv_pow]
    norm_num at hn ⊢
    exact hn
  · intro n
    change E (f ∘ dilation (-(n:ℤ))) = _
    rw [GasketInfiniteEnergy.energy_dilation,zpow_neg,zpow_natCast,← inv_pow]
    norm_num

end BCCK.GasketEnergyCutoffs
