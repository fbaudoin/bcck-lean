module
public import BCCK.SourceKilledNamedPart
public import BCCK.SourceBallKilledGenerator
public import BCCK.EnergyWeakAssociation
public import BCCK.WeakFormIsometryTransport

/-! # The genuine original named part has the FULL actual killed-generator graph

The literal original inclusion is codRestricted using proved support, and
its full weak graph transports through the actual onto form equivalence.
Original generator-domain equality and supported-state density are derived.
No target part association, support-only criterion or graph premise is added.
-/
@[expose] public section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter UniformSpace
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
namespace BCCK.SourceKilledPartAssociation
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
  [ProperSpace X]
  (hD : Dense {a : V | ∃ f : X → ℝ, Continuous f ∧ (ι a : X → ℝ) =ᵐ[μ] f})
  (hUniform : ∀ ψ : X → ℝ, Continuous ψ → HasCompactSupport ψ → ∀ ε : ℝ, 0 < ε →
    ∃ (w : V) (f : X → ℝ), Continuous f ∧ HasCompactSupport f ∧
      (ι w : X → ℝ) =ᵐ[μ] f ∧ ∀ x, |f x-ψ x| ≤ ε)
  (dh CV : ℝ)
  (hvol : ∀ x : X, ∀ a > 0, μ (Metric.ball x a) ≤ ENNReal.ofReal (CV*a^dh))
  (z : X) (R : ℝ)
local notation "Part" => SourceNamedCoreCompletion.part μ p P B r dw c C hcv hCv
  hlaw hlower hupper hp hsym s ι hassoc z R
local notation "G" => SourceNamedCoreCompletion.equivalence μ p P B r dw c C hcv hCv
  hlaw hlower hupper hp hsym s ι hj hassoc z R
local notation "CL" => SourceCompactCoreCompletion.completedEmbedding μ p P ℱ B hadapt hsmp hc
  r dw c C hdw hcv hCv hlaw hlower hupper hp hsym s dh CV hvol z R
local notation "D" => OriginalCompactCore.core μ p hp hn mass hsym r C hu s z R
local notation "O" => LinearIsometry.fromCompletion (Submodule.subtypeₗᵢ D)


local notation "e" => SourceKilledNamedPart.equivalence μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym s ι hj hassoc hD hUniform dh CV hvol z R
local notation "S" => SourceBallKilledState.space μ z R
local notation "R₁" => SymmetricSemigroupResolvent.operator (T z R) (ct z R) (kc z R)
local notation "inj" => SymmetricSemigroupResolvent.injective_operator (T z R) (ct z R)
  (kc z R) (ks z R) (ka z R) (kz z R)
local notation "rsym" => SymmetricSemigroupResolvent.inner_operator (T z R) (ct z R)
  (kc z R) (ks z R)
local notation "sign" => SemigroupClosedEnergy.coreSign (T z R) (ct z R) (kc z R)
  (ks z R) (ka z R) (kz z R)
local notation "A" => SourceBallKilledGenerator.operator μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R

/-- The literal original part inclusion, in its proved actual supported state. -/
def inclusion : Part →L[ℝ] S :=
  ((ι.comp (Part).toSubmodule.subtypeL).codRestrict (S).toSubmodule (fun u ↦ by
    change ι (u : V) ∈ SourceBallKilledState.space μ z R
    rw [SourceKilledNamedPart.ambient μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp hsym s ι hj hassoc hD hUniform dh CV hvol z R u]
    exact (kj z R (e u)).property))
local notation "I" => inclusion μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym s ι hj hassoc hD hUniform dh CV hvol z R

/-- The inclusion retains the exact original given L² representative. -/
theorem inclusion_ambient (u : Part) : (I u : Lp ℝ 2 μ) = ι (u : V) := rfl

/-- The original inclusion agrees with the actual killed-energy inclusion after equivalence. -/
theorem inclusion_eq (u : Part) : I u = kj z R (e u) :=
  Subtype.ext (SourceKilledNamedPart.ambient μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp hsym s ι hj hassoc hD hUniform dh CV hvol z R u)

/-- Its energy is EXACTLY the original named form restricted to the true part. -/
theorem energy_inclusion (u v : Part) :
    ClosedFormAssociation.energy I u v = ClosedFormAssociation.energy ι (u : V) (v : V) := rfl

/-- The FULL named-part weak graph is the actual original killed-generator graph. -/
theorem weakGraph_iff (f a : S) :
    ClosedFormAssociation.WeakGraph I f a ↔ (f,a) ∈ (A).graph := by
  change ClosedFormAssociation.WeakGraph I f a ↔
    (f,a) ∈ (SymmetricResolventOperator.operator R₁ inj).graph
  exact (WeakFormIsometryTransport.weakGraph_iff e I (kj z R)
    (fun u ↦ inclusion_eq μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp hsym s ι hj hassoc hD hUniform dh CV hvol z R u) f a).trans
    (EnergyWeakAssociation.weakGraph_iff R₁ inj rsym sign f a)

/-- The genuine named part is dense in the supported state, not all ambient L². -/
theorem denseRange_inclusion : DenseRange I := by
  change Dense (Set.range I)
  apply (SourceBallKilledGenerator.dense_domain μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp hsym z R).mono
  intro f hf
  let u : (A).domain := ⟨f,hf⟩
  have hg : (f,A u) ∈ (A).graph := LinearPMap.mem_graph A u
  obtain ⟨v,hv,_⟩ := (weakGraph_iff μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp hsym s ι hj hassoc hD hUniform dh CV hvol z R f (A u)).mpr hg
  exact ⟨v,hv⟩

include hj hD hUniform dh CV hvol in
/-- The literal original form equation characterizes the ENTIRE actual killed generator. -/
theorem original_weakGraph_iff (f a : S) :
    (∃ u : Part, ι (u : V) = (f : Lp ℝ 2 μ) ∧ ∀ v : Part,
      ClosedFormAssociation.energy ι (u : V) (v : V) =
        -inner ℝ (a : Lp ℝ 2 μ) (ι (v : V))) ↔ (f,a) ∈ (A).graph := by
  rw [← weakGraph_iff μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp hsym s ι hj hassoc hD hUniform dh CV hvol z R f a]
  constructor
  · rintro ⟨u,huf,henergy⟩
    refine ⟨u,Subtype.ext huf,?_⟩
    intro v
    exact henergy v
  · rintro ⟨u,huf,henergy⟩
    refine ⟨u,congrArg (fun v : S ↦ (v : Lp ℝ 2 μ)) huf,?_⟩
    intro v
    exact henergy v
end BCCK.SourceKilledPartAssociation
