module

public import BCCK.AdaptedScalarTimeIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Coarser scalar measurability of pathwise integrals on sigma-finite spaces

Finite spatial cutoffs and bounded scalar truncations fit the genuine finite-
measure L² theorem. Pathwise dominated convergence then removes both cutoffs.
Only a.e. pathwise integrability is required; no expected absolute integral or
finite total spatial volume is imposed.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

namespace BCCK.CoarserScalarIntegral

/-- A bounded Borel scalar truncation, preserving every sufficiently small value exactly. -/
def truncate (n : ℕ) (z : ℝ) : ℝ := if ‖z‖ ≤ n then z else 0

/-- Actual scalar truncation is Borel measurable. -/
theorem measurable_truncate (n : ℕ) : Measurable (truncate n) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id measurable_const

/-- The truncation is uniformly bounded by its actual integer level. -/
theorem norm_truncate_le (n : ℕ) (z : ℝ) : ‖truncate n z‖ ≤ n := by
  unfold truncate
  split_ifs with h
  · exact h
  · simp only [norm_zero]
    positivity

/-- The truncation is dominated by the original absolute value. -/
theorem norm_truncate_le_norm (n : ℕ) (z : ℝ) : ‖truncate n z‖ ≤ ‖z‖ := by
  unfold truncate
  split_ifs with h
  · exact le_rfl
  · simpa only [norm_zero] using norm_nonneg z

/-- Every finite original scalar is eventually left unchanged. -/
theorem eventually_truncate_eq (z : ℝ) : ∀ᶠ n : ℕ in atTop, truncate n z = z := by
  obtain ⟨N, hN⟩ := exists_nat_ge ‖z‖
  filter_upwards [eventually_ge_atTop N] with n hn
  exact ite_eq_left (hN.trans (by exact_mod_cast hn))

variable {Y Ω : Type*} [MeasurableSpace Y] [mΩ : MeasurableSpace Ω]
  (ν : Measure Y) [SigmaFinite ν] (P : Measure Ω) [IsFiniteMeasure P]

/-- A.e. pathwise absolute convergence suffices for coarser sample measurability of
the original sigma-finite-space integral. Expected absolute convergence is not required. -/
theorem aestronglyMeasurable (f : Y × Ω → ℝ) (hf : Measurable f)
    (σ : MeasurableSpace Ω) (hσ : σ ≤ mΩ)
    (ha : ∀ᵐ y ∂ν, AEStronglyMeasurable[σ] (fun ω ↦ f (y, ω)) P)
    (hi : ∀ᵐ ω ∂P, Integrable (fun y ↦ f (y, ω)) ν) :
    AEStronglyMeasurable[σ] (fun ω ↦ ∫ y, f (y, ω) ∂ν) P := by
  let : MeasurableSpace Ω := mΩ
  let G : ℕ → Ω → ℝ := fun n ω ↦
    ∫ y in spanningSets ν n, truncate n (f (y, ω)) ∂ν
  have hG (n : ℕ) : AEStronglyMeasurable[σ] (G n) P := by
    have : IsFiniteMeasure (ν.restrict (spanningSets ν n)) :=
      isFiniteMeasure_restrict.mpr (measure_spanningSets_lt_top ν n).ne
    have hm : Measurable (fun q : Y × Ω ↦ truncate n (f q)) :=
      (measurable_truncate n).comp hf
    have hLp : MemLp (fun q : Y × Ω ↦ truncate n (f q)) 2
        ((ν.restrict (spanningSets ν n)).prod P) :=
      MemLp.of_bound hm.aestronglyMeasurable n
        (Eventually.of_forall (fun q ↦ norm_truncate_le n (f q)))
    apply AdaptedScalarTimeIntegral.raw_integral_aestronglyMeasurable
      (ν.restrict (spanningSets ν n)) P _ hLp σ hσ
    filter_upwards [ae_restrict_of_ae ha] with y hy
    refine ⟨fun ω ↦ truncate n (hy.mk (fun ω ↦ f (y, ω)) ω),
      ((measurable_truncate n).comp hy.stronglyMeasurable_mk.measurable).stronglyMeasurable, ?_⟩
    exact hy.ae_eq_mk.fun_comp (truncate n)
  refine ⟨fun ω ↦ limUnder atTop (fun n ↦ (hG n).mk (G n) ω),
    (by
      let : MeasurableSpace Ω := σ
      exact StronglyMeasurable.limUnder (fun n ↦ (hG n).stronglyMeasurable_mk)), ?_⟩
  have hAll : ∀ᵐ ω ∂P, ∀ n : ℕ, G n ω = (hG n).mk (G n) ω :=
    ae_all_iff.mpr (fun n ↦ (hG n).ae_eq_mk)
  filter_upwards [hi, hAll] with ω hω hAllω
  have hD := tendsto_integral_of_dominated_convergence (fun y ↦ ‖f (y, ω)‖)
    (fun n ↦ (((measurable_truncate n).comp
      (hf.comp (measurable_id.prodMk measurable_const))).indicator
        (measurableSet_spanningSets ν n)).aestronglyMeasurable) hω.norm
    (fun n ↦ Eventually.of_forall (fun y ↦ by
      by_cases hy : y ∈ spanningSets ν n
      · simp only [indicator_of_mem hy]
        exact norm_truncate_le_norm n (f (y, ω))
      · simp only [indicator_of_notMem hy, norm_zero]
        exact norm_nonneg (f (y, ω))))
    (Eventually.of_forall (fun y ↦ by
      have hmem : ∀ᶠ n : ℕ in atTop, y ∈ spanningSets ν n :=
        (eventually_ge_atTop (spanningSetsIndex ν y)).mono
          (fun _ hn ↦ mem_spanningSets_of_index_le ν y hn)
      apply (tendsto_congr' (f₁ := fun n : ℕ ↦ (spanningSets ν n).indicator
        (fun y ↦ truncate n (f (y, ω))) y) (f₂ := fun _ ↦ f (y, ω)) ?_).mpr
        tendsto_const_nhds
      filter_upwards [hmem, eventually_truncate_eq (f (y, ω))] with n hn ht
      simp only [indicator_of_mem hn, ht]))
  have he : (fun n : ℕ ↦ ∫ y, (spanningSets ν n).indicator
      (fun y ↦ truncate n (f (y, ω))) y ∂ν) = (fun n ↦ G n ω) := by
    funext n
    exact integral_indicator (measurableSet_spanningSets ν n)
  dsimp only [Function.comp_def, id_eq] at hD
  rw [he] at hD
  have ht : Tendsto (fun n ↦ (hG n).mk (G n) ω) atTop (𝓝 (∫ y, f (y, ω) ∂ν)) :=
    (tendsto_congr' (Eventually.of_forall (fun n ↦ (hAllω n).symm))).mpr hD
  exact ht.limUnder_eq.symm

end BCCK.CoarserScalarIntegral
