module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Range

/-! # Actual nested dense finite grids of strictly positive original times

A dense sequence in (0,h] and the endpoint h produce nested finite grids. Their
union approaches EVERY time in [0,h], including zero, without inserting a zero
future increment or assuming a discrete-time hitting theorem.
-/

@[expose] public section
open Set Filter TopologicalSpace
open scoped Topology NNReal Classical
noncomputable section
namespace BCCK.DensePositiveTimeGrid

/-- An actual dense sequence of strictly positive times not exceeding the original horizon. -/
def sequence (h : ℝ≥0) (hh : 0 < h) : ℕ → Ioc (0 : ℝ≥0) h := by
  let : Nonempty (Ioc (0 : ℝ≥0) h) := ⟨⟨h, hh, le_rfl⟩⟩
  exact denseSeq (Ioc (0 : ℝ≥0) h)

/-- The original endpoint and the first n actual dense positive times. -/
def grid (h : ℝ≥0) (hh : 0 < h) (n : ℕ) : Finset ℝ≥0 :=
  insert h ((Finset.range n).image (fun k ↦ (sequence h hh k : ℝ≥0)))

/-- Every actual grid observation has positive future time. -/
theorem positive (h : ℝ≥0) (hh : 0 < h) (n : ℕ) : ∀ u ∈ grid h hh n, 0 < u := by
  intro u hu
  rcases Finset.mem_insert.mp hu with rfl | hu
  · exact hh
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu
    exact (sequence h hh k).property.1

/-- All grid observations lie within the same original horizon. -/
theorem le_horizon (h : ℝ≥0) (hh : 0 < h) (n : ℕ) : ∀ u ∈ grid h hh n, u ≤ h := by
  intro u hu
  rcases Finset.mem_insert.mp hu with rfl | hu
  · exact le_rfl
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu
    exact (sequence h hh k).property.2

/-- The endpoint is retained at every finite level. -/
theorem horizon_mem (h : ℝ≥0) (hh : 0 < h) (n : ℕ) : h ∈ grid h hh n :=
  Finset.mem_insert_self ..

/-- The actual finite grids increase; no observation is discarded at a refinement. -/
theorem monotone (h : ℝ≥0) (hh : 0 < h) : Monotone (grid h hh) := by
  intro n m hnm
  exact Finset.insert_subset_insert h (Finset.image_subset_image (Finset.range_mono hnm))

/-- Every chosen actual positive time belongs to all sufficiently refined grids. -/
theorem eventually_mem (h : ℝ≥0) (hh : 0 < h) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (sequence h hh k : ℝ≥0) ∈ grid h hh n := by
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩

/-- The actual sequence meets each open neighborhood of EVERY compact-horizon time. -/
theorem hits_open (h : ℝ≥0) (hh : 0 < h) (u : ℝ≥0) (hu : u ≤ h)
    (U : Set ℝ≥0) (hU : IsOpen U) (huU : u ∈ U) :
    ∃ k : ℕ, (sequence h hh k : ℝ≥0) ∈ U := by
  have hclosure : u ∈ closure (Ioc (0 : ℝ≥0) h) := by
    rw [closure_Ioc (ne_of_lt hh)]
    exact ⟨bot_le, hu⟩
  obtain ⟨v, hvU, hvIoc⟩ := (mem_closure_iff.mp hclosure) U hU huU
  have : Nonempty (Ioc (0 : ℝ≥0) h) := ⟨⟨h, hh, le_rfl⟩⟩
  have hd : DenseRange (sequence h hh) := by
    unfold sequence
    exact denseRange_denseSeq _
  exact hd.exists_mem_open (hU.preimage continuous_subtype_val) ⟨⟨v, hvIoc⟩, hvU⟩

end BCCK.DensePositiveTimeGrid
