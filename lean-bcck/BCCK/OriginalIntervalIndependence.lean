module
public import BCCK.IsonormalData

/-! # Independent interval noise on the original probability space -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace BCCK.OriginalIntervalIndependence

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (D : IsonormalData.Data H Ω P)

theorem covariance_eq_inner (f g : TemporalNoise.Space H) :
    covariance (D.W f) (D.W g) P = inner ℝ f g := by
  rw [covariance_eq_sub (D.memLp f) (D.memLp g), D.centered f, zero_mul, sub_zero]
  exact D.pairing f g

omit [IsProbabilityMeasure P] in
theorem supportedSigma_eq_comap (A : Set ℝ) :
    D.supportedSigma A = MeasurableSpace.comap
      (fun ω (f : TemporalNoise.supported (H := H) A) ↦ D.W f ω) inferInstance := by
  simp only [IsonormalData.Data.supportedSigma, MeasurableSpace.pi, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp, Function.comp_def]

theorem independent_supportedSigma {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : Disjoint A B) :
    Indep (D.supportedSigma A) (D.supportedSigma B) P := by
  rw [supportedSigma_eq_comap, supportedSigma_eq_comap]
  have hG := D.gaussian.comp_right
    (Sum.elim (fun f : TemporalNoise.supported (H := H) A ↦ (f : TemporalNoise.Space H))
      (fun g : TemporalNoise.supported (H := H) B ↦ (g : TemporalNoise.Space H)))
  have hG' : IsGaussianProcess
      (Sum.elim (fun f : TemporalNoise.supported (H := H) A ↦ D.W f)
        (fun g : TemporalNoise.supported (H := H) B ↦ D.W g)) P :=
    hG.congr (fun u ↦ by cases u <;> exact Filter.EventuallyEq.rfl)
  apply hG'.indepFun_of_covariance_eq_zero
    (fun f ↦ (D.measurable f).aemeasurable)
    (fun g ↦ (D.measurable g).aemeasurable)
  intro f g
  rw [covariance_eq_inner]
  exact TemporalNoise.inner_eq_zero_of_disjoint hA hB hAB _ _ f.property g.property

theorem independent_augmented {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : Disjoint A B) :
    Indep (PAM.IndependenceCompletion.augment (D.supportedSigma A) P)
      (PAM.IndependenceCompletion.augment (D.supportedSigma B) P) P :=
  PAM.IndependenceCompletion.indep_augment (independent_supportedSigma D hA hB hAB)

/-- Every family of pairwise disjoint temporal supports gives jointly independent raw noise. -/
theorem iIndep_supportedSigma {J : Type*} (A : J → Set ℝ)
    (hA : ∀ j, MeasurableSet (A j)) (hdis : Pairwise (fun j k ↦ Disjoint (A j) (A k))) :
    iIndep (fun j ↦ D.supportedSigma (A j)) P := by
  have hG := D.gaussian.comp_right
    (fun p : (j : J) × TemporalNoise.supported (H := H) (A j) ↦ (p.2 : TemporalNoise.Space H))
  have hi : iIndepFun (fun j ω (f : TemporalNoise.supported (H := H) (A j)) ↦ D.W f ω) P := by
    apply hG.iIndepFun_of_covariance_eq_zero
      (fun j (f : TemporalNoise.supported (H := H) (A j)) ↦ (D.measurable f).aemeasurable)
    intro j k hjk f g
    rw [covariance_eq_inner]
    exact TemporalNoise.inner_eq_zero_of_disjoint (hA j) (hA k) (hdis hjk) _ _
      f.property g.property
  simp_rw [supportedSigma_eq_comap]
  exact hi

/-- Null augmentation preserves the actual finite intersections specifying joint independence. -/
theorem iIndep_augmented {J : Type*} (A : J → Set ℝ)
    (hA : ∀ j, MeasurableSet (A j)) (hdis : Pairwise (fun j k ↦ Disjoint (A j) (A k))) :
    iIndep (fun j ↦ PAM.IndependenceCompletion.augment (D.supportedSigma (A j)) P) P := by
  classical
  apply (iIndep_iff _ _).mpr
  intro S f hf
  have h (j : J) : ∃ g : Set Ω, MeasurableSet[D.supportedSigma (A j)] g ∧
      (j ∈ S → f j =ᵐ[P] g) := by
    by_cases hj : j ∈ S
    · obtain ⟨g,hg,hfg⟩ := hf j hj
      exact ⟨g,hg,fun _ ↦ hfg⟩
    · exact ⟨∅, @MeasurableSet.empty Ω (D.supportedSigma (A j)), fun h ↦ (hj h).elim⟩
  choose g hg hfg using h
  calc
    _ = P (⋂ j ∈ S, g j) :=
      measure_congr (S.eventuallyEqSet_iInter hfg)
    _ = ∏ j ∈ S, P (g j) := (iIndep_supportedSigma D A hA hdis).meas_biInter (fun j _ ↦ hg j)
    _ = _ := Finset.prod_congr rfl (fun j hj ↦ (measure_congr (hfg j hj)).symm)

end BCCK.OriginalIntervalIndependence
