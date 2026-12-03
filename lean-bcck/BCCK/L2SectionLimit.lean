module
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
/-! # Genuine L² series limits retain actual parameter-section sums

A genuine L² limit agrees with any AE pointwise limit of its chosen class
representatives, by a true subsequence converging AE. Countable finite-sum
representative identities extend this to actual sectionwise series. Arbitrary
normed targets and measures are retained, without a separability or dominating
moment-envelope premise.
-/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace BCCK.L2SectionLimit
variable {A V : Type*} [MeasurableSpace A] [NormedAddCommGroup V] (ν : Measure A)

/-- A true L² limit is its actual AE parameterwise limit, for arbitrary normed targets. -/
theorem ae_eq_of_limit (u : ℕ → Lp V 2 ν) (F : Lp V 2 ν) (g : A → V)
    (hu : Tendsto u atTop (𝓝 F))
    (hg : ∀ᵐ a ∂ν, Tendsto (fun n ↦ u n a) atTop (𝓝 (g a))) : F =ᵐ[ν] g := by
  obtain ⟨σ,hσ,hs⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  filter_upwards [hs,hg] with a hs hg
  exact tendsto_nhds_unique hs (hg.comp hσ.tendsto_atTop)

/-- The SAME actual L² class sum has its genuine AE parameterwise series value. -/
theorem ae_eq_of_hasSum (u : ℕ → Lp V 2 ν) (F : Lp V 2 ν) (g : A → V)
    (hu : HasSum u F) (hg : ∀ᵐ a ∂ν, HasSum (fun n ↦ u n a) (g a)) : F =ᵐ[ν] g := by
  apply ae_eq_of_limit ν (fun n ↦ ∑ k ∈ Finset.range n, u k) F g hu.tendsto_sum_nat
  have ha : ∀ᵐ a ∂ν, ∀ n : ℕ,
      (∑ k ∈ Finset.range n, u k : Lp V 2 ν) a = ∑ k ∈ Finset.range n, u k a :=
    ae_all_iff.mpr (fun n ↦ Lp.coeFn_fun_finsetSum (Finset.range n) u)
  filter_upwards [ha,hg] with a ha hg
  exact hg.tendsto_sum_nat.congr' (Eventually.of_forall (fun n ↦ (ha n).symm))

end BCCK.L2SectionLimit
