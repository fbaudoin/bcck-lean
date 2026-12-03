module
public import BCCK.SampleL2TimeSections

/-! Actual sample sections of deterministic time cutoffs. -/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteRestartSampleRead

variable {A X Ω : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Ω]
  (ν : Measure A) (P : Measure Ω) (μ : Measure X) [SigmaFinite ν] [SigmaFinite P] [SigmaFinite μ]
local notation "Ξ" => SampleL2Sections.equivalence ν P μ
local notation "Φ" => NestedL2Equivalence.equivalence (ν.prod P) μ

/-- An exact physical product representative is retained in the actual original sample sections. -/
theorem read_physical (u : Lp (Lp ℝ 2 μ) 2 (ν.prod P)) (f : (A × Ω) × X → ℝ)
    (h : Φ u =ᵐ[(ν.prod P).prod μ] f) :
    ∀ᵐ q ∂ν.prod μ, (Ξ u q : Ω → ℝ) =ᵐ[P] (fun ω ↦ f ((q.1,ω),q.2)) := by
  have hs := SampleL2Sections.sections ν P μ u
  have hq := Measure.ae_ae_of_ae_prod
    ((SampleL2Sections.measurePreserving_shuffle ν P μ).quasiMeasurePreserving.ae_eq_comp h)
  filter_upwards [hs,hq] with q hs hq
  exact hs.trans hq

/-- An a.e. restriction on the original time coordinate reads as the same restriction
of the sample (L^2) classes. -/
theorem samples_cut (S : Set A) [DecidablePred (· ∈ S)] (hSm : MeasurableSet S)
    (u v : Lp (Lp ℝ 2 μ) 2 (ν.prod P))
    (h : v =ᵐ[ν.prod P] fun q ↦ if q.1 ∈ S then u q else 0) :
    ∀ᵐ q ∂ν.prod μ, Ξ v q = if q.1 ∈ S then Ξ u q else 0 := by
  have hV := Measure.ae_ae_of_ae_prod (NestedL2Sections.embedding_sections (ν.prod P) μ v)
  have hU := Measure.ae_ae_of_ae_prod (NestedL2Sections.embedding_sections (ν.prod P) μ u)
  have hS := Measure.ae_ae_of_ae_prod h
  have hbV := Measure.ae_ae_of_ae_prod (SampleL2Sections.sections ν P μ v)
  have hbU := Measure.ae_ae_of_ae_prod (SampleL2Sections.sections ν P μ u)
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · filter_upwards [hV,hU,hS,hbV,hbU] with t hV hU hS hbV hbU
    have hp : ∀ᵐ ω ∂P, ∀ᵐ y ∂μ,
        Φ v ((t,ω),y) = if t ∈ S then Φ u ((t,ω),y) else 0 := by
      filter_upwards [hV,hU,hS] with ω hV hU hS
      filter_upwards [hV,hU,Lp.coeFn_zero ℝ 2 μ] with y hV hU h₀
      change Φ v ((t,ω),y) = v (t,ω) y at hV
      change Φ u ((t,ω),y) = u (t,ω) y at hU
      rw [hV]
      by_cases ht : t ∈ S
      · rw [ite_eq_left ht] at hS
        rw [ite_eq_left ht,hS,hU]
      · rw [ite_eq_right ht] at hS
        rw [ite_eq_right ht,hS]
        exact h₀
    have hm : MeasurableSet {q : Ω × X |
        Φ v ((t,q.1),q.2) = (if t ∈ S then Φ u ((t,q.1),q.2) else 0)} := by
      have hk (w : Lp (Lp ℝ 2 μ) 2 (ν.prod P)) :
          Measurable (fun q : Ω × X ↦ Φ w ((t,q.1),q.2)) :=
        (Lp.stronglyMeasurable _).measurable.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
      by_cases ht : t ∈ S
      · simpa only [ite_eq_left ht] using measurableSet_eq_fun (hk v) (hk u)
      · simpa only [ite_eq_right ht] using measurableSet_eq_fun (hk v) measurable_const
    have hp' := (Measure.ae_ae_comm (μ := P) (ν := μ) hm).mp hp
    filter_upwards [hbV,hbU,hp'] with y hbV hbU hp'
    apply Lp.ext
    filter_upwards [hbV,hbU,hp',Lp.coeFn_zero ℝ 2 P] with ω hbV hbU hp' h₀
    change Ξ v (t,y) ω = _
    rw [hbV]
    change Φ v ((t,ω),y) = _
    rw [hp']
    by_cases ht : t ∈ S
    · rw [ite_eq_left ht,ite_eq_left ht,hbU]
    · rw [ite_eq_right ht,ite_eq_right ht]
      exact h₀.symm
  · exact (Lp.stronglyMeasurable (Ξ v)).measurableSet_eq_fun
      ((Lp.stronglyMeasurable (Ξ u)).ite (measurable_fst hSm) stronglyMeasurable_const)

end BCCK.WhiteRestartSampleRead
