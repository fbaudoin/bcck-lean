module
public import BCCK.GasketAddresses
public import BCCK.GasketDilationSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! # Genuine measurable coding of every infinite ternary stream in the actual compact gasket

The geometric limit lies in every original prefix cell. No uniqueness of
addresses, geometric coding law or measure is supplied as a premise. -/

@[expose] public section
open Set Filter Function
open scoped Topology NNReal BCCK.GasketDilationSpace
noncomputable section
namespace BCCK.GasketCoding
open GasketCompactSet GasketAddresses
abbrev Digits := ℕ → Fin 3

/-- The root vertex of an arbitrary genuine prefix cell. -/
def vertex (a : Digits) (n : ℕ) : Compact :=
  ⟨word a n (GasketCompactSet.vertex 0),word_mem a n (GasketEdges.vertex_mem 0)⟩

theorem step (a : Digits) (n : ℕ) :
    dist (vertex a n) (vertex a (n+1)) ≤ Metric.diam (compact : Set Plane)*(1/2:ℝ)^n := by
  change dist (word a n (GasketCompactSet.vertex 0))
    (word a n (GasketCompactSet.map (a n) (GasketCompactSet.vertex 0))) ≤ _
  have hd := Metric.dist_le_diam_of_mem compact.isCompact.isBounded
    (GasketEdges.vertex_mem 0) (GasketEdges.map_mem (a n) (GasketEdges.vertex_mem 0))
  have h := ((lipschitz_word a n).dist_le_mul (GasketCompactSet.vertex 0)
    (GasketCompactSet.map (a n) (GasketCompactSet.vertex 0))).trans
    (mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ) ≤ (1/2)^n))
  simpa only [NNReal.coe_pow,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,mul_comm] using h

theorem cauchy (a : Digits) : CauchySeq (vertex a) :=
  cauchySeq_of_le_geometric (1/2:ℝ) (Metric.diam (compact : Set Plane)) (by norm_num) (step a)

local instance : IsClosed (compact : Set Plane) := compact.isCompact.isClosed
local instance : CompleteSpace Compact := inferInstance

def coding (a : Digits) : Compact := (cauchySeq_tendsto_of_complete (cauchy a)).choose

theorem vertex_tendsto (a : Digits) : Tendsto (vertex a) atTop (𝓝 (coding a)) :=
  (cauchySeq_tendsto_of_complete (cauchy a)).choose_spec

theorem continuous_word (n : ℕ) : Continuous (fun q : Digits × Plane ↦ word q.1 n q.2) := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    have hv : Continuous GasketCompactSet.vertex := continuous_of_discreteTopology
    exact ih.comp (continuous_fst.prodMk
      ((continuous_snd.add
        (hv.comp ((continuous_apply n).comp continuous_fst))).const_smul (1/2:ℝ)))

theorem continuous_vertex (n : ℕ) : Continuous (fun a ↦ vertex a n) :=
  ((continuous_word n).comp (continuous_id.prodMk continuous_const)).subtype_mk _

/-- The coding limit is genuinely measurable in the original product digit sigma algebra. -/
theorem measurable_coding : Measurable coding := by
  apply measurable_of_tendsto_metrizable
    (fun n ↦ (continuous_vertex n).measurable)
  exact tendsto_pi_nhds.mpr vertex_tendsto

theorem word_add (a : Digits) (n m : ℕ) :
    word a (n+m) = word a n ∘ word (fun j ↦ a (n+j)) m := by
  induction m with
  | zero => simp only [Nat.add_zero,word,Function.comp_id]
  | succ m ih =>
    rw [Nat.add_succ,word,ih,word]
    rfl

/-- The limit lies in its exact finite-prefix compact cell, not merely its closure. -/
theorem prefix_mem (a : Digits) (n : ℕ) :
    (coding a).val ∈ word a n '' (compact : Set Plane) := by
  have hc : IsClosed (word a n '' (compact : Set Plane)) :=
    (compact.isCompact.image (lipschitz_word a n).continuous).isClosed
  apply hc.mem_of_tendsto ((continuous_subtype_val.tendsto (coding a)).comp (vertex_tendsto a))
  filter_upwards [eventually_ge_atTop n] with m hm
  change word a m (GasketCompactSet.vertex 0) ∈ _
  rw [show m = n+(m-n) by omega,word_add]
  exact ⟨word (fun j ↦ a (n+j)) (m-n) (GasketCompactSet.vertex 0),
    word_mem _ _ (GasketEdges.vertex_mem 0),rfl⟩

theorem word_eq_of_prefix (a b : Digits) (n : ℕ) (h : ∀ k < n, a k = b k) :
    word a n = word b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [word,word,ih a b (fun k hk ↦ h k (Nat.lt_succ_of_lt hk)),h n (Nat.lt_succ_self n)]

/-- Every actual compact point is the coding of its genuine contraction address. -/
theorem coding_address (x : Compact) : coding (address x) = x := by
  have h : Tendsto (vertex (address x)) atTop (𝓝 x) := GasketAddresses.vertex_tendsto x
  exact tendsto_nhds_unique (vertex_tendsto (address x)) h

theorem surjective_coding : Function.Surjective coding := fun x ↦ ⟨address x,coding_address x⟩
end BCCK.GasketCoding
