module

public import BCCK.ContinuousHeatLawUniqueness
public import BCCK.ObservedMarkovGrid
public import BCCK.SourceHeatPathLaw

/-! # The law of the supplied continuous process is the constructed heat law -/

@[expose] public section

open Finset Function MeasureTheory Preorder ProbabilityTheory Set
open scoped NNReal ENNReal

noncomputable section

set_option maxHeartbeats 900000

namespace BCCK.OriginalHeatPathLaw

open DyadicGridLaw ObservedMarkovGrid

variable {X A : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [StandardBorelSpace X] [Nonempty X] [CompleteSpace X]
  [MeasurableSpace A]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (D : SourceHeatKernelProperties.TransitionData μ p A)
  (ha : Adapted D.filtration D.path)

local notation "T" => HeatProbabilityTransition.transition μ p k
local notation "Y" => fun (n j : ℕ) ↦ D.path (clock n j)

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]
  [StandardBorelSpace X] [Nonempty X] [CompleteSpace X] in
include ha in
/-- The original finite-stopping transition law gives the grid's one-step law
on every measurable event in the observed prefix. -/
theorem step (x : X) (n : ℕ) : PrefixStep (D.law x) (T (mesh n)) (Y n) := by
  intro j E B hE hB
  let s := clock n j
  let h := mesh n
  have hh : 0 < h := mesh_pos n
  have hc : clock n (j+1) = s+h := by
    simp only [clock, s, h, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  let q := observedPrefix (Y n) j
  have hmono (i : Finset.Iic j) : Measurable[D.filtration s] (D.path (clock n i)) := by
    have hle : clock n i ≤ s := by
      change (i.val : ℝ≥0) * mesh n ≤ (j : ℝ≥0) * mesh n
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.mem_Iic.mp i.property)
        (mesh n).coe_nonneg
    exact (ha (clock n i)).mono (D.filtration.mono hle) le_rfl
  have hq : Measurable[D.filtration s] q := by
    let : MeasurableSpace A := D.filtration s
    exact Measurable.of_eval hmono
  have hqm : Measurable q := hq.mono (D.filtration.le s) le_rfl
  let F := q ⁻¹' E
  have hFs : MeasurableSet[D.filtration s] F := hq hE
  have hF : MeasurableSet F := hqm hE
  let G := D.path (s+h) ⁻¹' B
  have hG : MeasurableSet G := D.measurable_path _ hB
  let a := G.indicator (fun _ : A ↦ (1:ℝ))
  let b := fun ω ↦ ∫ y in B, p h (D.path s ω) y ∂μ
  have hi : Integrable a (D.law x) := by
    let : IsProbabilityMeasure (D.law x) := D.probability x
    exact (integrable_const (1:ℝ)).indicator hG
  have hCE := StrongMarkovHeatDensity.deterministic μ (D.law x) D.filtration D.path
    (fun t : ℝ≥0 ↦ p t) (D.strong x) s h hh B hB
  have hae : ((D.law x)[a | D.filtration s]) =ᵐ[D.law x] b := by
    convert hCE using 2
    ext ω
    by_cases hω : D.path (s+h) ω ∈ B <;> simp [a, G, hω]
  let : IsProbabilityMeasure (D.law x) := D.probability x
  have hbI : Integrable b (D.law x) := integrable_condExp.congr hae
  have hbN (ω : A) : 0 ≤ b ω := integral_nonneg (k.nonneg h (NNReal.coe_pos.mpr hh) (D.path s ω))
  have hbL (ω : A) : ENNReal.ofReal (b ω) = T h (D.path s ω) B := by
    rw [HeatProbabilityTransition.transition_pos μ p k h hh (D.path s ω),
      withDensity_apply _ hB]
    exact ofReal_integral_eq_lintegral_ofReal
      (HeatTailDilation.row_integrable p μ k.mass h (NNReal.coe_pos.mpr hh) (D.path s ω)).integrableOn
      (ae_of_all _ (k.nonneg h (NNReal.coe_pos.mpr hh) (D.path s ω)))
  have hreal : (∫ ω in F, b ω ∂D.law x) = (D.law x).real (F ∩ G) := by
    calc
      _ = ∫ ω in F, ((D.law x)[a | D.filtration s]) ω ∂D.law x :=
        integral_congr_ae (ae_mono Measure.restrict_le_self hae.symm)
      _ = ∫ ω in F, a ω ∂D.law x := setIntegral_condExp (D.filtration.le s) hi hFs
      _ = _ := by rw [integral_indicator_const _ hG, smul_eq_mul, mul_one,
        Measure.real, Measure.real, Measure.restrict_apply hG, Set.inter_comm G F]
  change D.law x (F ∩ (D.path (clock n (j+1)) ⁻¹' B)) =
    ∫⁻ a in E, T h (DiscreteMarkovGrid.last j a) B ∂(D.law x).map q
  have hIntegrand : Measurable (fun a : DiscreteMarkovGrid.Prefix X j ↦
      T h (DiscreteMarkovGrid.last j a) B) :=
    (T h).measurable_coe hB |>.comp (DiscreteMarkovGrid.measurable_last j)
  rw [hc, setLIntegral_map hE hIntegrand hqm]
  calc
    _ = ENNReal.ofReal (∫ ω in F, b ω ∂D.law x) := by
      rw [hreal, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ = ∫⁻ ω in F, ENNReal.ofReal (b ω) ∂D.law x :=
      ofReal_integral_eq_lintegral_ofReal hbI.integrableOn (ae_of_all _ hbN)
    _ = _ := lintegral_congr hbL

variable
  (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
  (r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hl : ∀ t > 0, ∀ x y, c * t^(-r) *
    Real.exp (-(C * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t^(-r) *
    Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1)))))

include ha hp hdw hc hC hl hu in
/-- Any measurable continuous read of the original process has the exact
constructed path law at the same starting point. -/
theorem law_eq (x : X) (hzero : ∀ᵐ ω ∂D.law x, D.path 0 ω = x)
    (read : A → C(ℝ≥0, X)) (hr : Measurable read)
    (he : ∀ u, (fun ω ↦ read ω u) =ᵐ[D.law x] D.path u) :
    (D.law x).map read = SourceHeatPathLaw.law μ p k hp r dw c C hdw hc hC hl hu x := by
  let : IsProbabilityMeasure (D.law x) := D.probability x
  let : IsProbabilityMeasure ((D.law x).map read) := ⟨by rw [Measure.map_apply hr MeasurableSet.univ, preimage_univ, measure_univ]⟩
  apply ContinuousHeatLawUniqueness.eq_of_grids
  intro n
  rw [Measure.map_map (DyadicPathMeasurable.measurable_grid n) hr]
  have hg : DyadicPathMeasurable.grid n ∘ read =ᵐ[D.law x] fun ω j ↦ Y n j ω := by
    filter_upwards [ae_all_iff.mpr (fun j : ℕ ↦ he (clock n j))] with ω hω
    exact funext hω
  have hz : ∀ᵐ ω ∂D.law x, Y n 0 ω = x := by
    simpa only [clock, Nat.cast_zero, zero_mul] using hzero
  rw [Measure.map_congr hg, ObservedMarkovGrid.map_grid (D.law x) (T (mesh n)) (Y n)
      (fun j ↦ D.measurable_path (clock n j)) x hz (step μ p k D ha x n)]
  exact (SourceHeatPathLaw.grid_marginal μ p k hp r dw c C hdw hc hC hl hu x n).symm

omit [StandardBorelSpace X] [Nonempty X] [CompleteSpace X] [SigmaFinite μ] in
/-- Each starting law admits a measurable read of its almost surely
continuous original paths. -/
theorem exists_read (x : X)
    (hcont : ∀ᵐ ω ∂D.law x, Continuous (fun t ↦ D.path t ω)) :
    ∃ read : A → C(ℝ≥0, X), Measurable read ∧
      (∀ᵐ ω ∂D.law x, ∀ u, read ω u = D.path u ω) := by
  classical
  let bad := {ω | ¬ Continuous (fun t ↦ D.path t ω)}
  let N := toMeasurable (D.law x) bad
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : D.law x N = 0 :=
    (measure_toMeasurable bad).trans (ae_iff.mp hcont)
  have hc ω (hw : ω ∉ N) : Continuous (fun t ↦ D.path t ω) :=
    not_not.mp (fun h ↦ hw (subset_toMeasurable _ _ h))
  let read (ω : A) : C(ℝ≥0, X) :=
    if h : ω ∉ N then ⟨fun t ↦ D.path t ω, hc ω h⟩ else ContinuousMap.const _ x
  refine ⟨read, ContinuousMap.measurable_iff_eval.mpr ?_, ?_⟩
  · intro u
    have he : (fun ω ↦ read ω u) = Nᶜ.piecewise (D.path u) (fun _ ↦ x) := by
      funext ω
      by_cases h : ω ∈ N <;> simp [read, Set.piecewise, h]
    rw [he]
    exact (D.measurable_path u).piecewise hN.compl measurable_const
  · have hgood : ∀ᵐ ω ∂D.law x, ω ∉ N := by simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hN0
    filter_upwards [hgood] with ω hw u
    simp [read, hw]

include ha hp hdw hc hC hl hu in
/-- The actual supplied continuous process and the constructed heat process
have the same path law at each start. -/
theorem given_path_law (x : X)
    (hzero : ∀ᵐ ω ∂D.law x, D.path 0 ω = x)
    (hcont : ∀ᵐ ω ∂D.law x, Continuous (fun t ↦ D.path t ω)) :
    ∃ read : A → C(ℝ≥0, X), Measurable read ∧
      (∀ᵐ ω ∂D.law x, ∀ u, read ω u = D.path u ω) ∧
      (D.law x).map read = SourceHeatPathLaw.law μ p k hp r dw c C hdw hc hC hl hu x := by
  obtain ⟨read, hr, he⟩ := exists_read μ p D x hcont
  exact ⟨read, hr, he, law_eq μ p k D ha hp r dw c C hdw hc hC hl hu
    x hzero read hr (fun u ↦ he.mono fun _ hw ↦ hw u)⟩

end BCCK.OriginalHeatPathLaw
