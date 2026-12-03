module
public import BCCK.SourceFormPartQuasiContinuity
public import BCCK.SourceKilledNamedPart

/-! # Original capacity boundary values of the actual killed energy space

The proved SAME original named-part/killed-energy equivalence preserves the
actual original L² vector and full unshifted energy. It therefore transports the
compact-part quasi-continuous version and its capacity-zero full exterior
condition, including the sphere. This proves a form boundary condition, without
claiming that paths from quasi-every start avoid arbitrary capacity-zero sets.
-/
@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace BCCK.SourceKilledBoundaryQuasiContinuity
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
local notation "e" => SourceKilledNamedPart.equivalence μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym s ι hj hassoc hD hUniform dh CV hvol z R
include s hassoc hj hD hUniform dh CV hvol in
/-- Same-vector and same-energy original form version with literal zero exterior values. -/
theorem exists_version (w : KF z R) :
    ∃ v : V, ∃ g : X → ℝ,
      ι v = (kj z R w : Lp ℝ 2 μ) ∧
      ClosedFormAssociation.energy ι v v = KE z R w w ∧
      g =ᵐ[μ] (kj z R w : X → ℝ) ∧
      (∀ ε : ℝ, 0 < ε → ∃ U : Set X, IsOpen U ∧
        FormCapacity.capacity μ ι U ≤ ENNReal.ofReal (ε^2) ∧ ContinuousOn g Uᶜ) ∧
      (∀ x, x ∉ Metric.ball z R → g x=0) := by
  let u : Part := (e).symm w
  have heu : e u=w := (e).apply_symm_apply w
  have hv := SourceKilledNamedPart.ambient μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp hsym s ι hj hassoc hD hUniform dh CV hvol z R u
  change ι (u : V) = (kj z R (e u) : Lp ℝ 2 μ) at hv
  rw [heu] at hv
  have he := SourceKilledNamedPart.energy μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp hsym s ι hj hassoc hD hUniform dh CV hvol z R u u
  change ClosedFormAssociation.energy ι (u : V) (u : V) = KE z R (e u) (e u) at he
  rw [heu] at he
  obtain ⟨g,hg,hqc,hzero⟩ := SourceFormPartQuasiContinuity.exists_part_version
    μ p hp hn mass hsym r C hu s ι hj hassoc z R (u : V) u.property
  refine ⟨(u : V),g,hv,he,?_,hqc,hzero⟩
  simpa only [hv] using hg
include s hassoc hj hD hUniform dh CV hvol in
/-- Every other original-form quasi-continuous version has capacity-zero exterior discrepancy. -/
theorem boundary_capacity_zero (w : KF z R) (f : X → ℝ)
    (hf : f =ᵐ[μ] (kj z R w : X → ℝ))
    (hqc : ∀ ε : ℝ, 0 < ε → ∃ U : Set X, IsOpen U ∧
      FormCapacity.capacity μ ι U ≤ ENNReal.ofReal (ε^2) ∧ ContinuousOn f Uᶜ) :
    FormCapacity.capacity μ ι {x | x ∉ Metric.ball z R ∧ f x ≠ 0}=0 := by
  let u : Part := (e).symm w
  have heu : e u=w := (e).apply_symm_apply w
  have hv := SourceKilledNamedPart.ambient μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp hsym s ι hj hassoc hD hUniform dh CV hvol z R u
  change ι (u : V) = (kj z R (e u) : Lp ℝ 2 μ) at hv
  rw [heu] at hv
  apply SourceFormPartQuasiContinuity.part_boundary_capacity_zero
    μ p hp hn mass hsym r C hu s ι hj hassoc z R (u : V) u.property f _ hqc
  simpa only [hv] using hf
end BCCK.SourceKilledBoundaryQuasiContinuity
