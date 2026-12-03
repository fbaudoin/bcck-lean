module
public import BCCK.SourceDirichletFormContract
public import Mathlib.Topology.UrysohnsLemma

/-! # Compact cutoffs within the original regular Markovian form domain -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

namespace BCCK.RegularFormCutoff
open SourceDirichletFormContract

variable {X V : Type*} [MetricSpace X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [HereditarilyLindelofSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (μ : Measure X) [μ.IsOpenPosMeasure]
  (j : V →L[ℝ] Lp ℝ 2 μ)
  (hreg : Regular μ j) (hmark : Markovian μ j)

private def clip (z : ℝ) : ℝ := max 0 (min z 1)

private theorem clip_mem (z : ℝ) : clip z ∈ Icc 0 1 := by
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private theorem clip_clip_sub_eq_zero {z : ℝ} (hz : z ≤ 1) :
    clip (z - clip z) = 0 := by
  have hcl : z ≤ clip z := by
    unfold clip
    rw [min_eq_left hz]
    exact le_max_right _ _
  exact max_eq_left ((min_le_left _ _).trans (sub_nonpos.mpr hcl))

private theorem clip_clip_sub_eq_one {z : ℝ} (hz : 2 ≤ z) :
    clip (z - clip z) = 1 := by
  have h : 1 ≤ z - clip z := by linarith [(clip_mem z).2]
  exact (congrArg (max 0) (min_eq_right h)).trans (max_eq_right zero_le_one)

include hreg hmark in
/-- Regularity and two unit truncations give a genuine cutoff of the
same original form, with its essential support inside the prescribed open set. -/
theorem exists_cutoff {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ u : V, ∃ f : X → ℝ, (j u : X → ℝ) =ᵐ[μ] f ∧ Continuous f ∧
      EqOn f 1 K ∧ (∀ x, f x ∈ Icc 0 1) ∧
      IsCompact (support μ (j u)) ∧ support μ (j u) ⊆ U := by
  obtain ⟨b, hbK, hbcomp, hbU, _⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
  obtain ⟨u, g, hug, hgcont, _, hg⟩ :=
    hreg.uniform_dense b b.continuous hbcomp (1/4) (by norm_num)
  obtain ⟨v, hv, _⟩ := hmark (4 • u : V)
  obtain ⟨w, hw, _⟩ := hmark (4 • u - v : V)
  let f : X → ℝ := fun x ↦ clip (4 * g x - clip (4 * g x))
  have h4u : (j (4 • u) : X → ℝ) =ᵐ[μ] fun x ↦ 4 * g x := by
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
    filter_upwards [hug, Lp.coeFn_smul (4 : ℝ) (j u)] with x hx h4x
    simpa [hx] using h4x
  have haf : (j w : X → ℝ) =ᵐ[μ] f := by
    rw [map_sub] at hw
    filter_upwards [hw, hv, h4u, Lp.coeFn_sub (j (4 • u)) (j v)] with x hwx hvx h4x hsubx
    change j w x = clip _ at hwx
    change j v x = clip _ at hvx
    change j w x = clip (4 * g x - clip (4 * g x))
    rw [hwx, hsubx]
    change clip (j (4 • u) x - j v x) = _
    rw [hvx, h4x]
  have hfs : tsupport f ⊆ tsupport (b : X → ℝ) := by
    apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra hxb
    have hbz := image_eq_zero_of_notMem_tsupport hxb
    have hnear := (abs_lt.mp (hg x)).2
    rw [hbz, sub_zero] at hnear
    exact hx (clip_clip_sub_eq_zero (by linarith))
  have hf : Continuous f := by dsimp [f, clip]; fun_prop
  refine ⟨w, f, haf, hf, ?_, fun x ↦ clip_mem _, ?_, ?_⟩
  · intro x hx
    have hb1 : b x = 1 := hbK hx
    have hnear := (abs_lt.mp (hg x)).1
    rw [hb1] at hnear
    exact clip_clip_sub_eq_one (by linarith)
  · rw [support_eq_tsupport μ (j w) f hf haf]
    exact hbcomp.of_isClosed_subset isClosed_closure hfs
  · rw [support_eq_tsupport μ (j w) f hf haf]
    exact hfs.trans hbU

end BCCK.RegularFormCutoff
