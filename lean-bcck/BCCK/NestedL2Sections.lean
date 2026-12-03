module

public import BCCK.NestedL2Equivalence
public import BCCK.HilbertFieldRealization
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.Sequences

/-! # Actual section recovery for canonical nested/product L² representatives

Dense elementary approximation and genuine almost-everywhere subsequences
identify spatial sections without assuming measurable point evaluation on L².
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace BCCK.NestedL2Sections

/-- A genuine L² limit agrees with any actual pointwise a.e. limit of its representatives. -/
theorem ae_eq_of_L2_limit {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (u : ℕ → Lp ℝ 2 μ) (f : Lp ℝ 2 μ) (g : A → ℝ)
    (hu : Tendsto u atTop (𝓝 f))
    (hg : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (g x))) : g =ᵐ[μ] f := by
  obtain ⟨σ, hσ, hs⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  filter_upwards [hg, hs] with x hx hsx
  exact tendsto_nhds_unique (hx.comp hσ.tendsto_atTop) hsx

variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
  (ν : Measure T) (μ : Measure X) [SFinite ν] [SFinite μ]
open NestedL2Representative NestedL2Embedding

/-- Canonical jointly measurable representatives recover the original nested spatial classes a.e. -/
theorem embedding_sections (f : Lp (Lp ℝ 2 μ) 2 ν) :
    ∀ᵐ t ∂ν, (fun x ↦ embedding ν μ f (t, x)) =ᵐ[μ] (f t : X → ℝ) := by
  obtain ⟨u, hu, hconv⟩ := mem_closure_iff_seq_limit.mp
    ((Lp.simpleFunc.dense (E := Lp ℝ 2 μ) (μ := ν) (by norm_num)) f)
  let q : ℕ → Lp.simpleFunc (Lp ℝ 2 μ) 2 ν := fun n ↦ ⟨u n, hu n⟩
  let G : ℕ → SimpleFunc T (Lp ℝ 2 μ) := fun n ↦ Lp.simpleFunc.toSimpleFunc (q n)
  have hG n : G n =ᵐ[ν] (u n : T → Lp ℝ 2 μ) := Lp.simpleFunc.toSimpleFunc_eq_toFun (q n)
  have hrep n : (embedding ν μ (u n) : T × X → ℝ) =ᵐ[ν.prod μ] physical μ (G n) := by
    have he := embedding_elementary ν μ (q n)
    change embedding ν μ (u n) = elementary ν μ (q n) at he
    rw [he]
    exact realize_ae ν μ (G n) (Lp.simpleFunc.memLp (q n))
  obtain ⟨σ, hσ, hs⟩ := (tendstoInMeasure_of_tendsto_Lp hconv).exists_seq_tendsto_ae
  have hpconv : Tendsto (fun n ↦ embedding ν μ (u (σ n))) atTop (𝓝 (embedding ν μ f)) :=
    (embedding ν μ).continuous.continuousAt.tendsto.comp (hconv.comp hσ.tendsto_atTop)
  obtain ⟨τ, hτ, ht⟩ := (tendstoInMeasure_of_tendsto_Lp hpconv).exists_seq_tendsto_ae
  have ht' := Measure.ae_ae_of_ae_prod ht
  have hr := Measure.ae_ae_of_ae_prod (ae_all_iff.mpr hrep)
  filter_upwards [hs, ae_all_iff.mpr hG, ht', hr] with t hst hGt htt hrt
  let v : ℕ → Lp ℝ 2 μ := fun n ↦ G (σ (τ n)) t
  have hv : Tendsto v atTop (𝓝 (f t)) := by
    have hv' := hst.comp hτ.tendsto_atTop
    apply hv'.congr
    intro n
    exact (hGt (σ (τ n))).symm
  apply ae_eq_of_L2_limit μ v (f t) _ hv
  filter_upwards [htt, hrt] with x htx hrx
  apply htx.congr
  intro n
  exact hrx (σ (τ n))

section SigmaFinite
variable [SigmaFinite ν] [SigmaFinite μ]

/-- Every actual scalar product-L² field recovers the spatial classes of its canonical nested inverse. -/
theorem inverse_sections (F : Lp ℝ 2 (ν.prod μ)) :
    ∀ᵐ t ∂ν, (fun x ↦ F (t, x)) =ᵐ[μ]
      ((NestedL2Equivalence.equivalence ν μ).symm F t : X → ℝ) := by
  have hs := embedding_sections ν μ ((NestedL2Equivalence.equivalence ν μ).symm F)
  have he : embedding ν μ ((NestedL2Equivalence.equivalence ν μ).symm F) = F :=
    (NestedL2Equivalence.equivalence ν μ).apply_symm_apply F
  rw [he] at hs
  exact hs

/-- Arbitrary square-integrable joint representatives have the actual canonical nested sections a.e. -/
theorem raw_inverse_sections (F : T × X → ℝ) (hF : MemLp F 2 (ν.prod μ)) :
    ∀ᵐ t ∂ν, (fun x ↦ F (t, x)) =ᵐ[μ]
      ((NestedL2Equivalence.equivalence ν μ).symm (hF.toLp F) t : X → ℝ) := by
  have hs := inverse_sections ν μ (hF.toLp F)
  have he := Measure.ae_ae_eq_curry_of_prod hF.coeFn_toLp
  filter_upwards [hs, he] with t hst het
  exact het.symm.trans hst

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (J : H →ₗᵢ[ℝ] Lp ℝ 2 μ)

/-- Realized covariance-Hilbert fields recover their genuine spatial L² realization sectionwise a.e. -/
theorem hilbert_sections (f : Lp H 2 ν) :
    ∀ᵐ t ∂ν, (fun x ↦ HilbertFieldRealization.product ν μ J f (t, x)) =ᵐ[μ]
      (J (f t) : X → ℝ) := by
  have hs := embedding_sections ν μ (HilbertFieldRealization.nested ν μ J f)
  have ht := HilbertFieldRealization.nestedLinear_ae ν μ J f
  filter_upwards [hs, ht] with t hst htt
  change (HilbertFieldRealization.nested ν μ J f) t = J (f t) at htt
  rw [htt] at hst
  exact hst

end SigmaFinite

end BCCK.NestedL2Sections
