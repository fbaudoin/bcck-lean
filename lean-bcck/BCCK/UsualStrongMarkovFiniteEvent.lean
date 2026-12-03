module
public import BCCK.UsualStrongMarkovConditional

/-! # Usual strong Markov on the finite event of an arbitrary stopping time -/

@[expose] public section
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal
noncomputable section

namespace BCCK.UsualStrongMarkovFiniteEvent
open UsualStrongMarkovLimit

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
    (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)] (hP : Measurable P)
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)
    (hc : ∀ a, Continuous (fun t : ℝ≥0 ↦ B t a))
    (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B) (x : X)

local notation "Ωc" => NullMeasurableSpace Ω (P x)
local notation "forget" => PAM.ProbabilityCompletion.forget (P x)
local notation "Fc" => CompletedBallExitTime.filtration (P x) ℱ

include hP hadapt hc hsmp in
/-- The exact conditional law of the future holds on the finite event of any
usual stopping time. Both observables are set to zero on the infinite event. -/
theorem conditional (τ : Ωc → WithTop ℝ≥0) (hτ : IsStoppingTime (usual (P x) ℱ) τ)
    (u : ℝ≥0) (hu : 0 < u)
    (htrans : ∀ g : BoundedContinuousFunction X ℝ,
      Continuous (fun y ↦ ∫ a, g (B u a) ∂P y))
    (f : X → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ y, ‖f y‖ ≤ C) :
    let F : Set Ωc := {a | τ a ≠ ⊤}
    let L (a : Ωc) := f (B ((τ a).untopA + u) (forget a))
    let R (a : Ωc) := ∫ b, f (B u b) ∂P (B (τ a).untopA (forget a))
    Integrable (F.indicator L) (P x).completion ∧
      ((P x).completion)[F.indicator L | hτ.measurableSpace] =ᵐ[(P x).completion] F.indicator R := by
  dsimp only
  let F : Set Ωc := {a | τ a ≠ ⊤}
  let Bc (t : ℝ≥0) (a : Ωc) := B t (forget a)
  let L (a : Ωc) := f (Bc ((τ a).untopA+u) a)
  let H (z : X) := ∫ b, f (B u b) ∂P z
  let R (a : Ωc) := H (Bc (τ a).untopA a)
  have hFS : MeasurableSet[hτ.measurableSpace] F :=
    ((measurableSet_singleton ⊤).preimage hτ.measurable).compl
  have hF : MeasurableSet F := hτ.measurableSpace_le _ hFS
  have ha : StronglyAdapted (usual (P x) ℱ) Bc := by
    intro t
    have ht := CompletedBallExitTime.adapted_original (P x) B ℱ hadapt t
    exact (ht.mono ((Fc).le_rightCont t) le_rfl).stronglyMeasurable
  have hpre : Measurable[hτ.measurableSpace] (fun a ↦ Bc (τ a).untopA a) :=
    measurable_stoppedValue (ha.isStronglyProgressive_of_continuous (fun a ↦ hc (forget a))) hτ
  have hB : Measurable (Function.uncurry Bc) :=
    measurable_uncurry_of_continuous_of_measurable (fun a ↦ hc (forget a))
      (fun t ↦ (ha t).measurable.mono ((usual (P x) ℱ).le t) le_rfl)
  have hL : Measurable L :=
    hf.comp (hB.comp ((hτ.measurable'.untopA.add measurable_const).prodMk measurable_id))
  have hBu : Measurable (B u) := (hadapt u).mono (ℱ.le u) le_rfl
  let κ : Kernel X Ω := ⟨P,hP⟩
  have : IsMarkovKernel κ := ⟨inferInstanceAs (∀ z, IsProbabilityMeasure (P z))⟩
  have hH : Measurable H := ((hf.comp hBu).stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hRS : Measurable[hτ.measurableSpace] R := hH.comp hpre
  have hLi : Integrable L (P x).completion :=
    Integrable.of_bound hL.aestronglyMeasurable C (Eventually.of_forall (fun _ ↦ hb _))
  have hRi : Integrable R (P x).completion :=
    Integrable.of_bound (hRS.mono hτ.measurableSpace_le le_rfl).aestronglyMeasurable C
      (Eventually.of_forall (fun _ ↦ CompletedStrongMarkovLimit.norm_average_le P B u f C hb _))
  refine ⟨hLi.indicator hF,?_⟩
  apply EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le (hLi.indicator hF)
    (fun _ _ _ ↦ (hRi.indicator hF).integrableOn) ?_ (hRS.indicator hFS).stronglyMeasurable.aestronglyMeasurable
  intro A hA _
  change (∫ a in A, F.indicator R a ∂(P x).completion) =
    ∫ a in A, F.indicator L a ∂(P x).completion
  rw [setIntegral_indicator hF, setIntegral_indicator hF]
  let D (n : ℕ) : Set Ωc := A ∩ {a | τ a ≤ (n : ℝ≥0)}
  have hD (n : ℕ) : MeasurableSet (D n) :=
    (hτ.measurableSpace_le _ hA).inter ((usual (P x) ℱ).le _ _ (hτ (n:ℝ≥0)))
  have hDmono : Monotone D := by
    intro i j hij a ha
    have hti : τ a ≤ ((i:ℝ≥0):WithTop ℝ≥0) := ha.2
    refine ⟨ha.1,?_⟩
    change τ a ≤ ((j:ℝ≥0):WithTop ℝ≥0)
    exact hti.trans (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hij))
  have hUnion : (⋃ n, D n) = A ∩ F := by
    ext a
    simp only [D, F, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨n,ha,ht⟩
      exact ⟨ha,(ht.trans_lt (WithTop.coe_lt_top (n:ℝ≥0))).ne⟩
    · rintro ⟨ha,ht⟩
      lift τ a to ℝ≥0 using ht with t hta
      obtain ⟨n,hn⟩ := exists_nat_ge t
      exact ⟨n,ha,WithTop.coe_le_coe.mpr hn⟩
  have hEq (n : ℕ) :
      (∫ a in D n, R a ∂(P x).completion) = ∫ a in D n, L a ∂(P x).completion := by
    let σ (a : Ω) : ℝ≥0 := (min (τ a) (n:ℝ≥0)).untopA
    have hrep (a : Ωc) : (σ (forget a) : WithTop ℝ≥0) =
        min (τ a) (n:ℝ≥0) := by
      have hm : min (τ a) (n:ℝ≥0) ≠ ⊤ :=
        ((min_le_right _ _).trans_lt (WithTop.coe_lt_top (n:ℝ≥0))).ne
      change ((WithTop.untopA (min (τ a) (n:ℝ≥0)) : ℝ≥0) : WithTop ℝ≥0) = _
      rw [WithTop.untopA_eq_untop hm]
      exact WithTop.coe_untop _ hm
    have hσ : IsStoppingTime (usual (P x) ℱ) (fun a : Ωc ↦ (σ (forget a) : WithTop ℝ≥0)) := by
      simp_rw [hrep]
      exact hτ.min_const (n:ℝ≥0)
    have hDS : MeasurableSet[hσ.measurableSpace] (D n) := by
      have h := hτ.measurableSet_inter_le (isStoppingTime_const (usual (P x) ℱ) (n:ℝ≥0)) A hA
      refine ⟨h.1,fun t ↦ ?_⟩
      change MeasurableSet[(usual (P x) ℱ) t]
        (D n ∩ {a | (σ (forget a) : WithTop ℝ≥0) ≤ t})
      simp_rw [hrep]
      exact h.2 t
    have ht (a : Ωc) (h : a ∈ D n) : σ (forget a) = (τ a).untopA := by
      have hmin : min (τ a) (n:ℝ≥0) = τ a := min_eq_left h.2
      change (min (τ a) (n:ℝ≥0)).untopA = _
      rw [hmin]
    obtain ⟨hI,hcond⟩ := UsualStrongMarkovConditional.conditional
      P hP ℱ B hadapt hc hsmp x σ hσ u hu htrans f hf C hb
    calc
      _ = ∫ a in D n, (∫ b, f (B u b) ∂P (B (σ (forget a)) (forget a))) ∂(P x).completion :=
        setIntegral_congr_fun (hD n) (fun a haD ↦ by simp only [R,H,Bc,ht a haD])
      _ = ∫ a in D n, ((P x).completion)[(fun a : Ωc ↦ f (B (σ (forget a)+u) (forget a))) |
          hσ.measurableSpace] a ∂(P x).completion := integral_congr_ae (ae_restrict_of_ae hcond.symm)
      _ = ∫ a in D n, f (B (σ (forget a)+u) (forget a)) ∂(P x).completion :=
        setIntegral_condExp hσ.measurableSpace_le hI hDS
      _ = _ := setIntegral_congr_fun (hD n) (fun a haD ↦ by simp only [L,Bc,ht a haD])
  rw [← hUnion]
  exact tendsto_nhds_unique (tendsto_setIntegral_of_monotone hD hDmono hRi.integrableOn)
    ((tendsto_setIntegral_of_monotone hD hDmono hLi.integrableOn).congr'
      (Eventually.of_forall (fun n ↦ (hEq n).symm)))

include hP hadapt hc hsmp in
/-- For an almost-surely finite stopping time the unmasked observable has the
same exact conditional law. -/
theorem conditional_of_ae_finite (τ : Ωc → WithTop ℝ≥0)
    (hτ : IsStoppingTime (usual (P x) ℱ) τ)
    (hfinite : ∀ᵐ a ∂(P x).completion, τ a ≠ ⊤)
    (u : ℝ≥0) (hu : 0 < u)
    (htrans : ∀ g : BoundedContinuousFunction X ℝ,
      Continuous (fun y ↦ ∫ a, g (B u a) ∂P y))
    (f : X → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ y, ‖f y‖ ≤ C) :
    Integrable (fun a : Ωc ↦ f (B ((τ a).untopA+u) (forget a))) (P x).completion ∧
    ((P x).completion)[(fun a : Ωc ↦ f (B ((τ a).untopA+u) (forget a))) |
      hτ.measurableSpace] =ᵐ[(P x).completion]
      (fun a : Ωc ↦ ∫ b, f (B u b) ∂P (B (τ a).untopA (forget a))) := by
  obtain ⟨hI,h⟩ := conditional P hP ℱ B hadapt hc hsmp x τ hτ u hu htrans f hf C hb
  let F : Set Ωc := {a | τ a ≠ ⊤}
  have hF (G : Ωc → ℝ) : F.indicator G =ᵐ[(P x).completion] G := by
    filter_upwards [hfinite] with a ha
    exact indicator_of_mem (show a ∈ F from ha) G
  exact ⟨hI.congr (hF _), (condExp_congr_ae (hF _).symm).trans (h.trans (hF _))⟩

end BCCK.UsualStrongMarkovFiniteEvent
