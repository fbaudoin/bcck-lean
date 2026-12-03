module
public import BCCK.ColoredChaosMildSolution
public import BCCK.PredictableChronology
public import BCCK.PredictableVectorNoise
public import BCCK.ChaosDivergenceProjection

/-! # Original positive-order mild solution data

The literal heat-weighted field is integrated in the original covariance
completion. The mild equation identifies every fixed-parameter solution
value with a class in original scalar noise L².
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal NNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace BCCK.ColoredMildCompetitor
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (γ : ℝ) {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p hp) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p hp)))

local notation "RK" => RieszKernel.kernel γ p
local notation "hK" => RieszKernel.measurable γ p hp

/-- Literal original scalar integrand at a fixed horizon and starting spatial point. -/
def integrand (u : (ℝ≥0 × X) × Ω → ℝ) (T : ℝ≥0) (x : X)
    (q : (ℝ × Ω) × X) : ℝ :=
  AdditiveHeatConvolution.kernel p T x (q.1.1,q.2) * u ((q.1.1.toNNReal,q.2),q.1.2)

local notation "Φ" => integrand p

/-- The original integrability clauses use admissible spatial sections and their
square-integrable signed potential, without a uniform bound on the field. -/
structure Field where
  value : (ℝ≥0 × X) × Ω → ℝ
  measurable_value : Measurable value
  adapted_value : ∀ x, Adapted D.filtration (fun t ω ↦ value ((t,x),ω))
  membership : ∀ T x, MemLp (AdmissibleJointFields.physical μ (K := RK) (Φ value T x)) 2
    (((GivenScalarIntegral.timeMeasure T).prod P).prod μ)
  admissible : ∀ T x, ∀ᵐ q ∂(GivenScalarIntegral.timeMeasure T).prod P,
    AdmissibleTests.Admissible μ RK (fun y ↦ Φ value T x (q,y))

variable (u : Field μ p hp γ D)

/-- Joint measurability passes to the literal fixed-terminal field. -/
theorem measurable_integrand (T : ℝ≥0) (x : X) : Measurable (Φ u.value T x) := by
  have ha : Measurable (fun q : (ℝ × Ω) × X ↦ ((q.1.1.toNNReal,q.2), q.1.2)) := by
    exact ((measurable_real_toNNReal.comp measurable_fst.fst).prodMk measurable_snd).prodMk
      measurable_fst.snd
  exact ((AdditiveHeatConvolution.measurable_kernel p hp T x).comp
    (measurable_fst.fst.prodMk measurable_snd)).mul (u.measurable_value.comp ha)

/-- Adaptation passes to the literal scalar integrand at every original time. -/
theorem adapted_integrand (T : ℝ≥0) (x : X) (s : ℝ) (y : X) :
    AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ Φ u.value T x ((s,ω),y)) P := by
  have hm : AEStronglyMeasurable[D.filtration s.toNNReal]
      (fun ω ↦ u.value ((s.toNNReal,y),ω)) P :=
    (u.adapted_value y s.toNNReal).aestronglyMeasurable
  exact hm.const_mul (AdditiveHeatConvolution.kernel p T x (s,y))

/-- Genuine finite scalar term on the original probability space and original noise. -/
def term (T : ℝ≥0) (x : X) : ColoredScalarTerms.Term μ (K := RK) hK D where
  horizon := T
  field := Φ u.value T x
  membership := u.membership T x
  measurable_field := measurable_integrand μ p hp γ D u T x
  admissible_field := u.admissible T x
  adapted_field := Filter.Eventually.of_forall fun s ↦
    Filter.Eventually.of_forall (adapted_integrand μ p hp γ D u T x s)

/-- The original mild identity for the literal heat-weighted integral. -/
structure Solution (u₀ : X → ℝ) (β : ℝ) extends Field μ p hp γ D where
  mild : ∀ T x, (fun ω ↦ value ((T,x),ω)) =ᵐ[P]
    (fun ω ↦ HeatInitialProfile.value μ p u₀ T x +
      β * ColoredScalarTerms.value basis (term μ p hp γ D toField T x) ω)

local notation "𝓣" => TemporalNoise.Space (RieszSobolev.Sobolev μ γ p hp)

/-- The deterministic mean as a genuine original degree-zero class. -/
def constant (c : ℝ) : FiniteWienerPolynomials.NoiseL2 D :=
  FiniteWienerPolynomials.gradeIntegral D basis 0 (PAM.OrderedWienerFull.scalarKernel 𝓣 c)

variable (u₀ : X → ℝ) (β : ℝ) (s : Solution μ p hp γ D basis u₀ β)

/-- The actual adjoint class of the original predictable input. -/
def divergenceClass (T : ℝ≥0) (x : X) : FiniteWienerPolynomials.NoiseL2 D :=
  let v := ColoredScalarTerms.target basis (term μ p hp γ D s.toField T x)
  GaussianDivergence.divergence D basis
    ⟨ChronologicalDivergenceSeries.reading D v,
      (PredictableChronology.divergence_eq_ito D basis v).choose⟩

/-- The original adjoint class represents the actual terminal scalar integral. -/
theorem divergenceClass_ae (T : ℝ≥0) (x : X) :
    (divergenceClass μ p hp γ D basis u₀ β s T x).val =ᵐ[P]
      ColoredScalarTerms.value basis (term μ p hp γ D s.toField T x) := by
  let e := term μ p hp γ D s.toField T x
  let v := ColoredScalarTerms.target basis e
  have h := (PredictableChronology.divergence_eq_ito D basis v).choose_spec
  exact (Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 P ↦ (f : Ω → ℝ)) h)).trans
    (ColoredScalarTerms.value_ae basis e)

/-- The original fixed-parameter solution class furnished by the original mild equation. -/
def noiseValue (T : ℝ≥0) (x : X) : FiniteWienerPolynomials.NoiseL2 D :=
  constant μ p hp γ D basis (HeatInitialProfile.value μ p u₀ T x) +
    β • divergenceClass μ p hp γ D basis u₀ β s T x

/-- Actual a.e. agreement with the competing solution field at every fixed parameter. -/
theorem noiseValue_ae (T : ℝ≥0) (x : X) :
    (noiseValue μ p hp γ D basis u₀ β s T x).val =ᵐ[P] (fun ω ↦ s.value ((T,x),ω)) := by
  let m := constant μ p hp γ D basis (HeatInitialProfile.value μ p u₀ T x)
  let z := divergenceClass μ p hp γ D basis u₀ β s T x
  have hm : m.val =ᵐ[P] (fun _ ↦ HeatInitialProfile.value μ p u₀ T x) :=
    HilbertWienerTransport.integral_zero_ae D basis _
  filter_upwards [hm, divergenceClass_ae μ p hp γ D basis u₀ β s T x, s.mild T x,
    Lp.coeFn_add m.val (β • z.val), Lp.coeFn_smul β z.val] with ω hmean hz hu ha hs
  change (m.val + β • z.val) ω = _
  rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hmean, hz]
  exact hu.symm

/-- Pointwise second-moment membership follows from the original mild equation. -/
theorem memLp_value (T : ℝ≥0) (x : X) : MemLp (fun ω ↦ s.value ((T,x),ω)) 2 P :=
  (Lp.memLp (noiseValue μ p hp γ D basis u₀ β s T x).val).ae_eq
    (noiseValue_ae μ p hp γ D basis u₀ β s T x)

/-- The original temporal class lies in original vector noise L². -/
def vector (T : ℝ≥0) (x : X) : WienerVectorNoise.Space D :=
  let v := ColoredScalarTerms.target basis (term μ p hp γ D s.toField T x)
  ⟨ChronologicalDivergenceSeries.reading D v, PredictableVectorNoise.reading_mem D basis v⟩

/-- The original temporal class belongs to the actual closed divergence domain. -/
theorem vector_mem_domain (T : ℝ≥0) (x : X) :
    (vector μ p hp γ D basis u₀ β s T x).val ∈ (GaussianDivergence.divergence D basis).domain :=
  (PredictableChronology.divergence_eq_ito D basis
    (ColoredScalarTerms.target basis (term μ p hp γ D s.toField T x))).choose

local notation "M" => fun T x ↦ constant μ p hp γ D basis (HeatInitialProfile.value μ p u₀ T x)
local notation "N" => noiseValue μ p hp γ D basis u₀ β s
local notation "G" => vector μ p hp γ D basis u₀ β s
local notation "hG" => vector_mem_domain μ p hp γ D basis u₀ β s
local notation "δ" => GaussianDivergence.divergence D basis
local notation "π" => ScalarChaosProjection.projection D basis
local notation "Q" => VectorChaosProjection.projection D basis

/-- Every source competitor has the prescribed degree-zero mean class. -/
theorem coefficient_zero (T : ℝ≥0) (x : X) : π 0 (N T x).val = (M T x).val := by
  have hm : π 0 (M T x).val = (M T x).val :=
    ScalarChaosProjection.projection_grade D basis 0
      (PAM.OrderedWienerFull.scalarKernel 𝓣 (HeatInitialProfile.value μ p u₀ T x))
  change π 0 ((M T x).val + β • (δ ⟨(G T x).val,hG T x⟩).val) = _
  rw [map_add, map_smul, hm,
    ChaosDivergenceProjection.scalar_projection_zero_divergence D basis (G T x) (hG T x),
    smul_zero, add_zero]

/-- The successor grade is creation applied to the corresponding grade of the
same original predictable input. -/
theorem coefficient_succ (n : ℕ) (T : ℝ≥0) (x : X) :
    π (n+1) (N T x).val = β • (δ ⟨(Q n (G T x)).val,
      ChaosDivergenceProjection.projection_mem_domain D basis n (G T x)⟩).val := by
  have hm : π (n+1) (M T x).val = 0 :=
    ScalarChaosProjection.projection_grade_ne D basis (n+1) 0 (Nat.succ_ne_zero n)
      (PAM.OrderedWienerFull.scalarKernel 𝓣 (HeatInitialProfile.value μ p u₀ T x))
  let p := π (n+1)
  let m := (M T x).val
  let d := (δ ⟨(G T x).val,hG T x⟩).val
  change p (m + β • d) = _
  calc
    _ = p m + p (β • d) := p.map_add m _
    _ = β • p d := by rw [p.map_smul, show p m = 0 from hm, zero_add]
    _ = _ := congrArg (fun z : Lp ℝ 2 P ↦ β • z)
      (ChaosDivergenceProjection.scalar_projection_divergence D basis n (G T x) (hG T x))

end BCCK.ColoredMildCompetitor
