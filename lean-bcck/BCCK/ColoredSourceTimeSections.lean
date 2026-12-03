module
public import BCCK.GivenSpatialTimeSections
public import BCCK.ColoredRandomizedPotential
public import BCCK.PositiveTimeL2Equivalence
public import BCCK.NestedSectionsOnProduct
/-! # Actual original colored lift and literal signed-potential product sections

The canonical sample-L² reader of each actual chronological source lift
retains the signed potential of its original jointly measurable chaos term.
Every order, including zero, and the original outer coupling are retained.
-/
@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
namespace BCCK.ColoredSourceTimeSections
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2 * γ < r) (hC : 0 ≤ C)
  (hD : 0 < 1 + 2 * γ - r)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable)))

local notation "J" => RieszSobolev.realization μ γ p k.measurable

local notation "ν" => PAM.HilbertStepEnergy.timeMeasure
set_option maxHeartbeats 800000 in
/-- The actual original chronological lift read as original sample-L² classes. -/
abbrev source_field (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    Lp (Lp ℝ 2 P) 2 ((ν).prod μ) := by
  have K := ColoredHeatSignedRows.actualKernel μ p k.measurable k.nonneg k.mass
    k.symmetric k.chapman r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T hT x
  have reader := GivenSpatialTimeSections.lift μ J D basis n
  simp (config := {instances := true}) only [ColoredRandomizedPrior.realInner_eq] at K reader
  set_option backward.isDefEq.respectTransparency true in
    set_option backward.isDefEq.respectTransparency.types true in
      with_reducible exact reader K

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
set_option maxHeartbeats 800000 in
/-- Genuine NN-time sections retain the actual randomized original source row. -/
theorem source_sections (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    ∀ᵐ t ∂ν, ∀ᵐ z ∂μ,
      (source_field μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T hT x (t,z)
        : Ω → ℝ) =ᵐ[P]
      (fun ω ↦ ColoredRandomizedPrior.source_image μ p k r C hu γ hγ hγr hC hD
        u₀ h₀ hb β D basis n T hT x (t : ℝ) (z,ω)) := by
  let K := ColoredHeatSignedRows.actualKernel μ p k.measurable k.nonneg k.mass
    k.symmetric k.chapman r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T hT x
  let helper := GivenSpatialTimeSections.lift_sections μ J D basis n
  simp (config := {instances := true}) only [ColoredRandomizedPrior.realInner_eq] at K helper ⊢
  have h := helper K
  simp (config := {instances := true}) only
    [source_field, ColoredRandomizedPrior.source_image, K,
      ColoredHeatSpatialPrior.rowAt, ColoredHeatSpatialPrior.actualRow,
      ColoredHeatSignedRows.actualRow, ColoredHeatSignedRows.sourceRowFunction,
      Real.toNNReal_coe, ColoredRandomizedPrior.realInner_eq] at h ⊢
  set_option backward.isDefEq.respectTransparency true in
    set_option backward.isDefEq.respectTransparency.types true in
      with_reducible exact h
/-- The source potential recursion transferred by the genuine original time measure map. -/
abbrev physical_inside_nn (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :=
  PositiveTimeL2Equivalence.measurePreserving_coe.quasiMeasurePreserving.ae
    (ColoredRandomizedPotential.source_physical_inside μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis n T hT x)

set_option maxHeartbeats 800000 in
/-- Iterated original time/spatial/sample sections equal the literal signed potential. -/
abbrev physical_sections_inside (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :=
  (source_sections μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T hT x).and
    (physical_inside_nn μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T hT x) |>.mono
      (q := fun (t : NNReal) ↦ ∀ hsp : 0 < (t : ℝ), ∀ _ : (t : ℝ) < T, ∀ᵐ z ∂μ,
        (source_field μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T hT x (t,z)
          : Ω → ℝ) =ᵐ[P]
        (fun ω ↦ ∫ y, ColoredHeatPriorPotential.spatialWeight p γ β (T-(t:ℝ)) x z y *
          ColoredChaosJointField.termField μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n
            ((⟨((t:ℝ),y),hsp⟩ : ColoredChaosJointField.Parameter X),ω) ∂μ))
      (fun t ht hsp hst ↦ by
        filter_upwards [ht.1,ht.2 hsp hst] with z hz hp
        exact hz.trans hp)
/-- The original nth jointly measurable chaos coefficient, zero outside positive time. -/
def coefficient (n : ℕ) (q : (ℝ × Ω) × X) : ℝ :=
  if hs : 0 < q.1.1 then
    ColoredChaosJointField.termField μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n
      ((⟨(q.1.1,q.2),hs⟩ : ColoredChaosJointField.Parameter X),q.1.2)
  else 0

/-- Literal original source coefficient measurability. -/
theorem measurable_coefficient (n : ℕ) : Measurable
    (coefficient μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n) := by
  let S : Set ((ℝ × Ω) × X) := {q | 0 < q.1.1}
  have hf : Measurable (fun q : S ↦
      ColoredChaosJointField.termField μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n
        ((⟨(q.val.1.1,q.val.2),q.property⟩ : ColoredChaosJointField.Parameter X),q.val.1.2)) :=
    (ColoredChaosJointField.measurable_termField μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis n).comp (by fun_prop)
  have hg : Measurable (fun _ : (Sᶜ : Set ((ℝ × Ω) × X)) ↦ (0 : ℝ)) := measurable_const
  exact hf.dite hg (measurableSet_lt measurable_const measurable_fst.fst)

/-- The original signed spatial potential of βp times the nth source coefficient. -/
def potential (n : ℕ) (T : ℝ) (x : X) (q : (ℝ × Ω) × X) : ℝ :=
  ∫ y, ColoredHeatPriorPotential.spatialWeight p γ β (T-q.1.1) x q.2 y *
    coefficient μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n (q.1,y) ∂μ

include k in
/-- Joint measurability of the original signed integral. -/
theorem measurable_potential (n : ℕ) (T : ℝ) (x : X) : Measurable
    (potential μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T x) := by
  have hw : Measurable (fun q : (((ℝ × Ω) × X) × X) ↦
      ColoredHeatPriorPotential.spatialWeight p γ β (T-q.1.1.1) x q.1.2 q.2) := by
    exact ((RieszKernel.measurable γ p k.measurable).ennreal_toReal.comp
      (measurable_fst.snd.prodMk measurable_snd)).mul
      (measurable_const.mul (k.measurable.comp
        ((measurable_const.sub measurable_fst.fst.fst).prodMk
          (measurable_const.prodMk measurable_snd))))
  have hm := hw.mul ((measurable_coefficient μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis n).comp
      (measurable_fst.fst.prodMk measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

set_option maxHeartbeats 800000 in
/-- Product-a.e. original parameter classes retain the literal signed potential
strictly inside the chronological source window. -/
theorem physical_sections_product_inside (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    ∀ᵐ q ∂(ν).prod μ, 0 < (q.1 : ℝ) → (q.1 : ℝ) < T →
      (source_field μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T hT x q
        : Ω → ℝ) =ᵐ[P]
      (fun ω ↦ potential μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T x
        (((q.1:ℝ),ω),q.2)) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let S : Set (NNReal × X) := {q | 0 < (q.1 : ℝ) ∧ (q.1 : ℝ) < T}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const (NNReal.continuous_coe.measurable.comp
      measurable_fst)).inter (measurableSet_lt
        (NNReal.continuous_coe.measurable.comp measurable_fst) measurable_const)
  let g : (NNReal × X) × Ω → ℝ := fun q ↦
    potential μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T x
      (((q.1.1:ℝ),q.2),q.1.2)
  have hg : Measurable g :=
    (measurable_potential μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T x).comp
      (((NNReal.continuous_coe.measurable.comp measurable_fst.fst).prodMk
        measurable_snd).prodMk measurable_fst.snd)
  have h := physical_sections_inside μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis n T hT x
  have he : ∀ᵐ t ∂ν, ∀ᵐ z ∂μ, (t,z) ∈ S →
      (source_field μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T hT x (t,z)
        : Ω → ℝ) =ᵐ[P] (fun ω ↦ g ((t,z),ω)) := by
    filter_upwards [h] with t ht
    by_cases hs : (0 : ℝ) < (t : ℝ) ∧ (t : ℝ) < T
    · filter_upwards [ht hs.1 hs.2] with z hz
      intro _
      simpa only [g,potential,coefficient,dite_eq_left hs.1] using hz
    · exact Filter.Eventually.of_forall (fun _ h ↦ (hs h).elim)
  have hp := NestedSectionsOnProduct.of_iterated ν μ P
    (source_field μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T hT x) S hS g hg he
  filter_upwards [hp] with q hq
  exact fun hsp hst ↦ hq ⟨hsp,hst⟩
end BCCK.ColoredSourceTimeSections
