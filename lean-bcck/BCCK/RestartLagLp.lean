module
public import BCCK.RestartLagMeasure

/-! The genuine elapsed-time zero-extension isometry on the original time and sample product. -/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.RestartLagLp

section Extension
variable {H A₀ : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace A₀] (ν : Measure A₀) (A : Set A₀) (hA : MeasurableSet A)
include hA

omit [NormedSpace ℝ H] in
theorem mem_indicator (f : Lp H 2 (ν.restrict A)) : MemLp (A.indicator f) 2 ν :=
  (memLp_indicator_iff_restrict hA.nullMeasurableSet).mpr (Lp.memLp f)

def extend (f : Lp H 2 (ν.restrict A)) : Lp H 2 ν :=
  (mem_indicator ν A hA f).toLp (A.indicator f)

omit [NormedSpace ℝ H] in
theorem extend_ae (f : Lp H 2 (ν.restrict A)) :
    (extend ν A hA f : A₀ → H) =ᵐ[ν] A.indicator f :=
  (mem_indicator ν A hA f).coeFn_toLp

def isometry : Lp H 2 (ν.restrict A) →ₗᵢ[ℝ] Lp H 2 ν where
  toFun := extend ν A hA
  map_add' f g := by
    apply Lp.ext
    refine (extend_ae ν A hA (f+g)).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_add (extend ν A hA f) (extend ν A hA g)).symm
    have h := (ae_restrict_iff' hA).mp (Lp.coeFn_add f g)
    filter_upwards [h, extend_ae ν A hA f, extend_ae ν A hA g] with t ht hf hg
    rw [Pi.add_apply,hf,hg]
    by_cases ha : t ∈ A
    · simp only [indicator_of_mem ha]
      exact ht ha
    · simp only [indicator_of_notMem ha,add_zero]
  map_smul' c f := by
    apply Lp.ext
    refine (extend_ae ν A hA (c • f)).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul c (extend ν A hA f)).symm
    have h := (ae_restrict_iff' hA).mp (Lp.coeFn_smul c f)
    filter_upwards [h, extend_ae ν A hA f] with t ht hf
    rw [Pi.smul_apply,hf]
    by_cases ha : t ∈ A
    · simp only [indicator_of_mem ha]
      exact ht ha
    · simp only [indicator_of_notMem ha,smul_zero]
  norm_map' f := by
    change ‖extend ν A hA f‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (extend_ae ν A hA f),
      eLpNorm_indicator_eq_eLpNorm_restrict hA.nullMeasurableSet]


end Extension

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : Measure Ω) [SFinite P] (a : ℝ≥0)
local notation "dt" => PAM.HilbertStepEnergy.timeMeasure
local notation "μ" => (dt).prod P
local notation "A" => Ioi a ×ˢ (univ : Set Ω)
local notation "hA" => measurableSet_Ioi.prod MeasurableSet.univ

/-- Physical time translation on the actual original ambient L². -/
theorem preserving_product :
    MeasurePreserving (fun q : ℝ≥0 × Ω ↦ (q.1-a,q.2)) ((μ).restrict (A)) μ := by
  rw [← Measure.restrict_prod_eq_prod_univ]
  exact (RestartLagMeasure.preserving_lag a).prod (MeasurePreserving.id P)

/-- The original ambient L² shift with deterministic zero before the start. -/
def productShift : Lp H 2 μ →ₗᵢ[ℝ] Lp H 2 μ :=
  (isometry μ (A) hA).comp
    (Lp.compMeasurePreservingₗᵢ ℝ _ (preserving_product P a))

/-- The actual class shift reads as the literal zero-filled time translation. -/
theorem productShift_ae (f : Lp H 2 μ) :
    (productShift P a f : ℝ≥0 × Ω → H) =ᵐ[μ]
      (A).indicator (fun q ↦ f (q.1-a,q.2)) := by
  let g := Lp.compMeasurePreserving _ (preserving_product P a) f
  change (extend μ (A) hA g : ℝ≥0 × Ω → H) =ᵐ[μ] _
  refine (extend_ae μ (A) hA g).trans ?_
  have hg := (ae_restrict_iff' hA).mp (Lp.coeFn_compMeasurePreserving f (preserving_product P a))
  filter_upwards [hg] with q hq
  by_cases h : q ∈ (A)
  · simpa only [indicator_of_mem h, Function.comp_apply] using hq h
  · simp only [indicator_of_notMem h]

end BCCK.RestartLagLp
