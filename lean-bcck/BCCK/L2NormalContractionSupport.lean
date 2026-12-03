module
public import BCCK.DominatedKernelNormalContraction
public import BCCK.L2SetProjection

/-! # Normal contractions preserve the actual measurable-set L² state

A zero-preserving pointwise normal contraction commutes with the genuine set
projection, hence preserves its actual closed range. This is support only and
makes no energy-domain, capacity or canonical boundary assertion.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace BCCK.L2NormalContractionSupport
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : Set X) (hS : MeasurableSet S)
  (C : ℝ → ℝ) (hc : LipschitzWith 1 C) (hzero : C 0 = 0)
local notation "Q" => L2SetProjection.operator μ S hS
local notation "N" => DominatedKernelNormalContraction.normalMap μ C hc hzero

theorem commute_projection (f : Lp ℝ 2 μ) : N (Q f) = Q (N f) := by
  apply Lp.ext
  filter_upwards [DominatedKernelNormalContraction.normalMap_ae μ C hc hzero (Q f),
    L2SetProjection.operator_ae μ S hS f, L2SetProjection.operator_ae μ S hS (N f),
    DominatedKernelNormalContraction.normalMap_ae μ C hc hzero f] with x hn hq hqn hnf
  change (N (Q f)) x = (Q (N f)) x
  rw [hn,hqn]
  simp only [Function.comp_apply] at *
  by_cases hx : x ∈ S
  · simp only [indicator_of_mem hx] at *
    rw [hq,hnf]
  · simp only [indicator_of_notMem hx] at *
    rw [hq,hzero]

theorem mem_range (u : (Q).range) : N (u : Lp ℝ 2 μ) ∈ (Q).range := by
  obtain ⟨f,hf⟩ := u.property
  refine ⟨N f, ?_⟩
  exact (commute_projection μ S hS C hc hzero f).symm.trans (congrArg N hf)
end BCCK.L2NormalContractionSupport
