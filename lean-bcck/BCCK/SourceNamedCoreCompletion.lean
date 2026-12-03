module
public import BCCK.SourceCompactCoreCompletion
public import BCCK.SourceFormCompactCore
/-! # Genuine compact-core completion of the original named associated form

The existing onto full-form isometry preserves original L² classes. It sends
the true compact-continuous interior core closure onto the closed part space
of the original given form. Both actual regularity halves transfer back to
heat energy; no killed-domain or boundary-capacity criterion is assumed.
-/

@[expose] public section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter UniformSpace
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
namespace BCCK.SourceNamedCoreCompletion
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (hc : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun s : ℝ≥0 ↦ B s ω))
  (r dw c C : ℝ) (hdw : 1 < dw) (hcv : 0 < c) (hCv : 0 < C)
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (hlower : ∀ s > 0, ∀ x y,
    c * s ^ (-r) * Real.exp (-(C * (dist x y ^ dw / s) ^ (1 / (dw - 1)))) ≤ p s x y)
  (hupper : ∀ s > 0, ∀ x y,
    p s x y ≤ C * s ^ (-r) * Real.exp (-(c * (dist x y ^ dw / s) ^ (1 / (dw - 1)))))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})

  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x)
  (s : SourceHeatKernelProperties.SemigroupData μ p)

local notation "hn" => SourceBallKilledSemigroup.nonneg p r dw c C hcv hlower
local notation "mass" => InteriorEnergyTransfer.row_mass_positive μ p P B hlaw
local notation "hu" => SubGaussianKernelBounds.uniform_upper p r dw c C hcv.le hCv.le hupper
local notation "F" => OriginalHeatEnergy.Space μ p hp hn mass hsym r C hu s
local notation "j" => OriginalHeatEnergy.inclusion μ p hp hn mass hsym r C hu s
local notation "E" => OriginalHeatEnergy.energy μ p hp hn mass hsym r C hu s
local notation "T" => SourceBallKilledState.evolution μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym
local notation "ct" => SourceBallKilledState.continuous_orbit μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym
local notation "kc" => SourceBallKilledState.norm_apply_le μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym
local notation "ks" => SourceBallKilledState.inner_evolution μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym
local notation "ka" => SourceBallKilledState.evolution_comp μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym
local notation "kz" => SourceBallKilledState.evolution_zero μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym
local notation "KF" => fun z R ↦ SemigroupClosedEnergy.Space (T z R) (ct z R) (kc z R)
  (ks z R) (ka z R) (kz z R)
local notation "kj" => fun z R ↦ SemigroupClosedEnergy.inclusion (T z R) (ct z R) (kc z R)
  (ks z R) (ka z R) (kz z R)
local notation "KE" => fun z R ↦ SemigroupClosedEnergy.energy (T z R) (ct z R) (kc z R)
  (ks z R) (ka z R) (kz z R)


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (ι : V →L[ℝ] Lp ℝ 2 μ) (hj : Function.Injective ι)
  (hassoc : ∀ f a : Lp ℝ 2 μ, (f,a) ∈ s.generator.graph ↔
    ClosedFormAssociation.WeakGraph ι f a)
local notation "L" => SourceClosedFormAssociation.identification
  μ p hp hn mass hsym r C hu s ι hassoc
local notation "onto" => SourceClosedFormAssociation.surjective_identification
  μ p hp hn mass hsym r C hu s ι hj hassoc
local notation "same" => SourceClosedFormAssociation.identification_ambient
  μ p hp hn mass hsym r C hu s ι hassoc
variable (z : X) (R : ℝ)
local notation "D" => OriginalCompactCore.core μ p hp hn mass hsym r C hu s z R
local notation "CD" => SourceFormCompactCore.core μ p hp hn mass hsym r C hu s ι hassoc z R
local notation "O" => LinearIsometry.fromCompletion (Submodule.subtypeₗᵢ D)

/-- The actual original named form-norm closure of its compact-continuous interior core. -/
def part : ClosedSubmodule ℝ V where
  toSubmodule := (CD).topologicalClosure
  isClosed' := Submodule.isClosed_topologicalClosure _

/-- Same original core completion, mapped through the honestly associated full form. -/
def map : Completion D →ₗᵢ[ℝ] V := (L).comp O

include hj in
/-- The complete original core image is EXACTLY the genuine original part closure. -/
theorem range_map : Set.range (map μ p P B r dw c C hcv hCv hlaw hlower hupper hp hsym s
    ι hassoc z R) =
    (part μ p P B r dw c C hcv hCv hlaw hlower hupper hp hsym s ι hassoc z R : Set V) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    apply (SourceFormCompactCore.closure_iff μ p hp hn mass hsym r C hu s ι hassoc z R (O t)).mpr
    change O t ∈ closure (D : Set F)
    rw [← SourceCompactCoreCompletion.original_completion_range μ p P B r dw c C hcv hCv
      hlaw hlower hupper hp hsym s z R]
    exact ⟨t,rfl⟩
  · intro v hv
    obtain ⟨u,rfl⟩ := onto v
    have hmem :=
      (SourceFormCompactCore.closure_iff μ p hp hn mass hsym r C hu s ι hassoc z R u).mp hv
    change u ∈ closure (D : Set F) at hmem
    rw [← SourceCompactCoreCompletion.original_completion_range μ p P B r dw c C hcv hCv
      hlaw hlower hupper hp hsym s z R] at hmem
    obtain ⟨t,ht⟩ := hmem
    exact ⟨t,congrArg L ht⟩

/-- The actual core isometry with its proved closed part codomain. -/
def toPart : Completion D →ₗᵢ[ℝ]
    part μ p P B r dw c C hcv hCv hlaw hlower hupper hp hsym s ι hassoc z R where
  toFun t := ⟨map μ p P B r dw c C hcv hCv hlaw hlower hupper hp hsym s ι hassoc z R t,by
    change map μ p P B r dw c C hcv hCv hlaw hlower hupper hp hsym s ι hassoc z R t ∈
      (part μ p P B r dw c C hcv hCv hlaw hlower hupper hp hsym s ι hassoc z R : Set V)
    rw [← range_map μ p P B r dw c C hcv hCv hlaw hlower hupper hp hsym s ι hj hassoc z R]
    exact ⟨t,rfl⟩⟩
  map_add' t u := Subtype.ext ((map μ p P B r dw c C hcv hCv hlaw hlower hupper hp hsym s
    ι hassoc z R).map_add t u)
  map_smul' a t := Subtype.ext ((map μ p P B r dw c C hcv hCv hlaw hlower hupper hp hsym s
    ι hassoc z R).map_smul a t)
  norm_map' t := (map μ p P B r dw c C hcv hCv hlaw hlower hupper hp hsym s ι hassoc z R).norm_map t

include hj in
/-- Onto membership is derived from the actual completion image and original form closure. -/
theorem surjective_toPart : Function.Surjective (toPart μ p P B r dw c C hcv hCv
    hlaw hlower hupper hp hsym s ι hj hassoc z R) := by
  intro v
  have h : (v : V) ∈
      (part μ p P B r dw c C hcv hCv hlaw hlower hupper hp hsym s
        ι hassoc z R : Set V) := v.property
  rw [← range_map μ p P B r dw c C hcv hCv hlaw hlower hupper hp hsym s ι hj hassoc z R] at h
  obtain ⟨u,huv⟩ := h
  exact ⟨u,Subtype.ext huv⟩

/-- Genuine original core completion and original part space are isometrically equivalent. -/
def equivalence : Completion D ≃ₗᵢ[ℝ]
    part μ p P B r dw c C hcv hCv hlaw hlower hupper hp hsym s ι hassoc z R :=
  LinearIsometryEquiv.ofSurjective
    (toPart μ p P B r dw c C hcv hCv hlaw hlower hupper hp hsym s ι hj hassoc z R)
    (surjective_toPart μ p P B r dw c C hcv hCv hlaw hlower hupper hp hsym s ι hj hassoc z R)

/-- The original part equivalence retains the exact original spatial L² vector. -/
theorem equivalence_ambient (u : Completion D) :
    ι (equivalence μ p P B r dw c C hcv hCv hlaw hlower hupper hp hsym s
      ι hj hassoc z R u : V) = j (O u) := same (O u)

include hj hassoc in
/-- BOTH given global regularity halves transfer through the proved onto full-form isometry. -/
theorem transferred_regularity
    (hD : Dense {a : V | ∃ f : X → ℝ, Continuous f ∧ (ι a : X → ℝ) =ᵐ[μ] f})
    (hUniform : ∀ ψ : X → ℝ, Continuous ψ → HasCompactSupport ψ → ∀ ε : ℝ, 0 < ε →
      ∃ (w : V) (f : X → ℝ), Continuous f ∧ HasCompactSupport f ∧
        (ι w : X → ℝ) =ᵐ[μ] f ∧ ∀ x, |f x-ψ x| ≤ ε) :
    Dense {a : F | ∃ f : X → ℝ, Continuous f ∧ (j a : X → ℝ) =ᵐ[μ] f} ∧
      (∀ ψ : X → ℝ, Continuous ψ → HasCompactSupport ψ → ∀ ε : ℝ, 0 < ε →
        ∃ (w : F) (f : X → ℝ), Continuous f ∧ HasCompactSupport f ∧
          (j w : X → ℝ) =ᵐ[μ] f ∧ ∀ x, |f x-ψ x| ≤ ε) := by
  constructor
  · apply Metric.dense_iff.mpr
    intro a ε hε
    obtain ⟨v,hv,hd⟩ := hD.exists_dist_lt (L a) hε
    obtain ⟨b,hb⟩ := onto v
    refine ⟨b,?_,?_⟩
    · change dist b a < ε
      rw [← (L).dist_map,hb,dist_comm]
      exact hd
    · obtain ⟨f,hf,hrep⟩ := hv
      refine ⟨f,hf,?_⟩
      rw [← same b,hb]
      exact hrep
  · intro ψ hc hcompact ε hε
    obtain ⟨v,f,hf,hfc,hrep,happ⟩ := hUniform ψ hc hcompact ε hε
    obtain ⟨w,hw⟩ := onto v
    refine ⟨w,f,hf,hfc,?_,happ⟩
    rw [← same w,hw]
    exact hrep
end BCCK.SourceNamedCoreCompletion
