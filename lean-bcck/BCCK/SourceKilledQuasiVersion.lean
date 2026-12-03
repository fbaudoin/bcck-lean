module
public import BCCK.SourceKilledOriginalEnergy
public import BCCK.SourceFormQuasiContinuity
public import BCCK.FormCapacityQuasiLocality
public import BCCK.SourceClosedFormAssociation
public import BCCK.SourceCompactCoreCompletion
/-! # Actual killed vectors have original-form quasi-continuous exterior versions

Every actual original killed-energy vector already has a same-L² original
form vector. Honest original regularity supplies a quasi-continuous version
for this SAME vector. The actual supported-state projection gives spatial
support, and the continuous exterior multiplier yields vanishing q.e. strictly
outside the CLOSED ball. No sphere-boundary or canonical part theorem follows.
-/

@[expose] public section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter UniformSpace
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
namespace BCCK.SourceKilledQuasiVersion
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


variable (z : X) (R : ℝ)
local notation "κ" => SourceBallKilledSemigroup.kernel
  μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp z R
local notation "A" => SourceBallKilledL2.operator
  μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "S" => SourceBallKilledState.space μ z R
local notation "oc" => OriginalHeatContraction.norm_apply_le μ p hp hn mass hsym r C hu s
local notation "os" => OriginalHeatContraction.inner_operator μ p hp hn mass hsym r C hu s


local notation "Q" => L2SetProjection.operator μ (Metric.ball z R) measurableSet_ball

omit [SecondCountableTopology X] [SFinite μ] in
/-- Actual supported-state vectors vanish a.e. off the original open ball. -/
theorem state_support (f : S) :
    ∀ᵐ x ∂μ, x ∉ Metric.ball z R → (f : X → ℝ) x = 0 := by
  have hf : Q (f : Lp ℝ 2 μ) = (f : Lp ℝ 2 μ) :=
    SupportedHilbertState.fixed Q (SourceBallKilledState.projection_idempotent μ z R) f
  have he := L2SetProjection.operator_ae μ (Metric.ball z R) measurableSet_ball f
  rw [hf] at he
  filter_upwards [he] with x hx hout
  rw [hx]
  exact Set.indicator_of_notMem hout _

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (ι : V →L[ℝ] Lp ℝ 2 μ) (hι : Function.Injective ι)
  (hassoc : ∀ f a : Lp ℝ 2 μ, (f,a) ∈ s.generator.graph ↔
    ClosedFormAssociation.WeakGraph ι f a)

include s hι hassoc in
/-- Same original killed/form state, actual q.c. version and exact exterior capacity conclusion. -/
theorem exists_version
    (hreg : Dense (SourceFormQuasiContinuity.compactContinuousCore μ ι)) (w : KF z R) :
    ∃ v : V, ∃ g : X → ℝ,
      ι v = (kj z R w : Lp ℝ 2 μ) ∧
      ClosedFormAssociation.energy ι v v ≤ 2 * KE z R w w ∧
      g =ᵐ[μ] (kj z R w : Lp ℝ 2 μ) ∧
      (∀ ε : ℝ, 0 < ε → ∃ U : Set X, IsOpen U ∧
        FormCapacity.capacity μ ι U ≤ ENNReal.ofReal (ε^2) ∧ ContinuousOn g Uᶜ) ∧
      FormCapacity.capacity μ ι {x | R < dist x z ∧ g x ≠ 0} = 0 := by
  obtain ⟨v,hv,he⟩ := SourceKilledOriginalEnergy.exists_given_form
    μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp hsym s z R
    ι hassoc w
  obtain ⟨g,hg,hqc⟩ := SourceFormQuasiContinuity.exists_version_of_compact_core
    μ p hp hn mass hsym r C hu s ι hι hassoc hreg v
  have hg' : g =ᵐ[μ] (kj z R w : Lp ℝ 2 μ) := by simpa only [hv] using hg
  refine ⟨v,g,hv,he,hg',hqc,?_⟩
  apply FormCapacityQuasiLocality.exterior_closed_ball μ ι g z R _ hqc
  have hs := state_support μ z R (kj z R w)
  filter_upwards [hg',hs] with x hx hy hout
  exact hx.trans (hy hout)
end BCCK.SourceKilledQuasiVersion
