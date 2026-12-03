module
public import BCCK.WhiteMildCompetitor
public import BCCK.PhysicalChaosProjection
public import BCCK.ChaosDivergenceProjection
public import BCCK.WhiteHeatSampleCoefficients
/-! # White mild solutions have the original heat-chaos coefficients

The original scalar and vector projections identify each coefficient of every
mild solution on the given noise and law. The induction uses each fixed terminal
heat integrand and the actual divergence. The full expansion then gives
almost-sure uniqueness at each fixed nonnegative time and spatial point.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteMildChaosCoefficients
private theorem linear_add_smul_of_zero {E F : Type*}
    [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (a b : E) (v : F) (c : ℝ)
    (ha : L a = 0) (hb : L b = v) : L (a + c • b) = c • v := by
  rw [map_add, map_smul, ha, hb, zero_add]

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧ (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r))
  (hr : r < 1) (hC : 0 ≤ C) (β : ℝ)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

variable (u : WhiteMildCompetitor.Solution μ p hp D basis u₀ β)
local notation "Time" => PAM.HilbertStepEnergy.timeMeasure
local notation "Ξ" => SampleL2Sections.equivalence Time P μ
local notation "Proj" => ScalarChaosProjection.projection D basis
local notation "N" => WhiteMildCompetitor.noiseValue μ p hp D basis u₀ β u
local notation "target" => WhiteMildCompetitor.target μ p hp D basis u.toField
local notation "sample" => WhiteMildCompetitor.sample μ p D u.toField
local notation "Γ" => GivenChronologicalCreation.lift D basis
local notation "OK" => WhiteHeatChronologicalRows.orderedKernel μ p hp hn hmass hsym hCK
  r C hu hr hC β u₀ h₀ hb D basis
local notation "K" => WhiteSourceChaosSum.kernels μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb
local notation "I" => HilbertWienerTransport.integral D basis
local notation "CV" => WhiteHeatSampleCoefficients.curve μ p hp hn hmass hsym hCK r C hu hr hC
  β u₀ h₀ hb D basis

def vector (T : ℝ≥0) (x : X) : WienerVectorNoise.Space D :=
  ⟨ChronologicalDivergenceSeries.reading D (target T x),
    PredictableVectorNoise.reading_mem D basis (target T x)⟩
local notation "VF" => vector μ p hp β u₀ D basis u

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem vector_mem_domain (T : ℝ≥0) (x : X) :
    (VF T x).val ∈ (GaussianDivergence.divergence D basis).domain :=
  (PredictableChronology.divergence_eq_ito D basis (target T x)).choose

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem divergence_vector (T : ℝ≥0) (x : X) :
    GaussianDivergence.divergence D basis
      ⟨(VF T x).val, vector_mem_domain μ p hp β u₀ D basis u T x⟩ =
      WhiteMildCompetitor.divergenceClass μ p hp D basis u.toField T x := by
  apply congrArg (GaussianDivergence.divergence D basis)
  exact Subtype.ext (WhiteMildCompetitor.reading_target μ p hp D basis u.toField T x)

local notation "Mean" => (fun (T : ℝ≥0) (x : X) ↦ WhiteMildCompetitor.constant μ D basis
  (HeatInitialProfile.value μ p u₀ (T : ℝ) x))
local notation "δ" => GaussianDivergence.divergence D basis
local notation "Q" => VectorChaosProjection.projection D basis
local notation "dom" => vector_mem_domain μ p hp β u₀ D basis u

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem value_decomposition (T : ℝ≥0) (x : X) :
    (N T x).val = (Mean T x).val + β • (δ ⟨(VF T x).val,dom T x⟩).val := by
  exact congrArg (fun z : FiniteWienerPolynomials.NoiseL2 D ↦ (Mean T x).val + β • z.val)
    (divergence_vector μ p hp β u₀ D basis u T x).symm

/-- The induction hypothesis identifies the next chronological lift as a physical class. -/
theorem lift_component_eq (n : ℕ) (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X)
    (hind : ∀ (S : ℝ≥0) (hS : 0 < (S : ℝ)) (y : X),
      Proj n (N S y).val = I n (K (S : ℝ) hS y n)) :
    letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    (Γ n (OK n (T : ℝ) hT x)).val =
      β • SampleL2Operator.operator Time P μ (Proj n) (target T x).val := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let op := SampleL2Operator.operator Time P μ (Proj n)
  have ht := WhiteMildCompetitor.sample_target μ p hp D basis u.toField T x
  have hi := WhiteMildCompetitor.sample_inside μ p hp D basis u₀ β u T x
  have ho := WhiteMildCompetitor.sample_outside μ p hp D basis u₀ β u T x
  have hg := WhiteHeatSampleCoefficients.sample_eq_curve μ p hp hn hmass hsym hCK
    r C hu hr hC β u₀ h₀ hb D basis n (T : ℝ) hT x
  have hopp := SampleL2Operator.sections Time P μ (Proj n) (target T x).val
  apply (Ξ).injective
  rw [map_smul]
  apply Lp.ext
  filter_upwards [hi,ho,hg,hopp,Lp.coeFn_smul β (Ξ (op (target T x).val))] with q hi ho hg hopp hmul
  have htq : Ξ (target T x).val q = sample T x q :=
    congrArg (fun f : Lp (Lp ℝ 2 P) 2 ((Time).prod μ) ↦ f q) ht
  have hm : (β • Ξ (op (target T x).val)) q = β • Ξ (op (target T x).val) q := by
    simpa only [Pi.smul_apply] using hmul
  by_cases hq : 0 < (q.1 : ℝ) ∧ (q.1 : ℝ) < (T : ℝ)
  · have hphi : Ξ (op (target T x).val) q =
        p ((T : ℝ) - (q.1 : ℝ)) x q.2 • I n (K (q.1 : ℝ) hq.1 q.2 n) := by
      calc
        _ = Proj n (Ξ (target T x).val q) := hopp
        _ = Proj n (sample T x q) := congrArg (Proj n) htq
        _ = Proj n (p ((T : ℝ) - (q.1 : ℝ)) x q.2 • (N q.1 q.2).val) :=
          congrArg (Proj n) (hi hq.1 hq.2)
        _ = p ((T : ℝ) - (q.1 : ℝ)) x q.2 • Proj n (N q.1 q.2).val := (Proj n).map_smul _ _
        _ = _ := congrArg (fun z : Lp ℝ 2 P ↦ p ((T : ℝ) - (q.1 : ℝ)) x q.2 • z)
          (hind q.1 hq.1 q.2)
    have hcv : CV n (T : ℝ) x q =
        (β * p ((T : ℝ) - (q.1 : ℝ)) x q.2) • I n (K (q.1 : ℝ) hq.1 q.2 n) := by
      simp only [WhiteHeatSampleCoefficients.curve,dite_eq_left hq]
    exact hg.trans (hcv.trans ((smul_smul β _ _).symm.trans
      ((congrArg (fun z : Lp ℝ 2 P ↦ β • z) hphi).symm.trans hm.symm)))
  · have hout : (q.1 : ℝ) ∉ Ioo (0 : ℝ) T := hq
    have hphi : Ξ (op (target T x).val) q = 0 :=
      hopp.trans ((congrArg (Proj n) (htq.trans (ho hout))).trans (Proj n).map_zero)
    have hcv : CV n (T : ℝ) x q = 0 := by
      simp only [WhiteHeatSampleCoefficients.curve,dite_eq_right hq]
    exact hg.trans (hcv.trans ((smul_zero β).symm.trans
      ((congrArg (fun z : Lp ℝ 2 P ↦ β • z) hphi).symm.trans hm.symm)))

/-- The same comparison holds for the original temporal reading. -/
theorem reading_lift_component_eq (n : ℕ) (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X)
    (hind : ∀ (S : ℝ≥0) (hS : 0 < (S : ℝ)) (y : X),
      Proj n (N S y).val = I n (K (S : ℝ) hS y n)) :
    ChronologicalDivergenceSeries.reading D (Γ n (OK n (T : ℝ) hT x)) =
      β • (VectorChaosProjection.projection D basis n (VF T x)).val := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let Θ := OriginalTemporalFubini.equivalence (H := Lp ℝ 2 μ) P
  have h := lift_component_eq μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb D basis u n T hT x hind
  have hread : ChronologicalDivergenceSeries.reading D (Γ n (OK n (T : ℝ) hT x)) =
      Θ (Γ n (OK n (T : ℝ) hT x)).val := rfl
  have hpj := PhysicalChaosProjection.reading_operator μ D basis n (target T x)
  exact hread.trans ((congrArg Θ h).trans
    ((map_smul Θ β _).trans
      (congrArg (fun z : Lp (TemporalNoise.Space (Lp ℝ 2 μ)) 2 P ↦ β • z) hpj)))

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem coefficient_zero (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :
    Proj 0 (N T x).val = I 0 (K (T : ℝ) hT x 0) := by
  have hm : Proj 0 (Mean T x).val = (Mean T x).val :=
    ScalarChaosProjection.projection_grade D basis 0
      (PAM.OrderedWienerFull.scalarKernel (WhiteNoiseSpace.Space μ)
        (HeatInitialProfile.value μ p u₀ (T : ℝ) x))
  have hz := ChaosDivergenceProjection.scalar_projection_zero_divergence D basis (VF T x) (dom T x)
  calc
    _ = Proj 0 ((Mean T x).val + β • (δ ⟨(VF T x).val,dom T x⟩).val) :=
      congrArg (Proj 0) (value_decomposition μ p hp β u₀ D basis u T x)
    _ = (Mean T x).val := by rw [map_add, map_smul, hm, hz, smul_zero, add_zero]
    _ = _ := rfl

theorem coefficient_succ (n : ℕ) (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X)
    (hind : ∀ (S : ℝ≥0) (hS : 0 < (S : ℝ)) (y : X),
      Proj n (N S y).val = I n (K (S : ℝ) hS y n)) :
    Proj (n+1) (N T x).val = I (n+1) (K (T : ℝ) hT x (n+1)) := by
  let F := VF T x
  have hQ := ChaosDivergenceProjection.projection_mem_domain D basis n F
  let G := Γ n (OK n (T : ℝ) hT x)
  obtain ⟨hG,he⟩ := PredictableChronology.divergence_eq_ito D basis G
  have hread := reading_lift_component_eq μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb D basis u n T hT x hind
  have hinput : (⟨ChronologicalDivergenceSeries.reading D G,hG⟩ : (δ).domain) =
      β • (⟨(Q n F).val,hQ⟩ : (δ).domain) := Subtype.ext hread
  have hd : δ ⟨ChronologicalDivergenceSeries.reading D G,hG⟩ = β • δ ⟨(Q n F).val,hQ⟩ :=
    (congrArg δ hinput).trans ((δ).map_smul β _)
  have hk : GivenChronologicalCreation.integral D basis G = I (n+1) (K (T : ℝ) hT x (n+1)) :=
    WhiteHeatChronologicalRows.integral_lift_kernel μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis n (T : ℝ) hT x
  have hcreation : β • (δ ⟨(Q n F).val,hQ⟩).val = I (n+1) (K (T : ℝ) hT x (n+1)) :=
    (congrArg Subtype.val hd).symm.trans (he.trans hk)
  have hm : Proj (n+1) (Mean T x).val = 0 :=
    ScalarChaosProjection.projection_grade_ne D basis (n+1) 0 (Nat.succ_ne_zero n)
      (PAM.OrderedWienerFull.scalarKernel (WhiteNoiseSpace.Space μ)
        (HeatInitialProfile.value μ p u₀ (T : ℝ) x))
  have hproj := ChaosDivergenceProjection.scalar_projection_divergence D basis n F (dom T x)
  calc
    _ = Proj (n+1) ((Mean T x).val + β • (δ ⟨F.val,dom T x⟩).val) :=
      congrArg (Proj (n+1)) (value_decomposition μ p hp β u₀ D basis u T x)
    _ = β • (δ ⟨(Q n F).val,hQ⟩).val :=
      linear_add_smul_of_zero (Proj (n+1)).toLinearMap _ _ _ β hm hproj
    _ = _ := hcreation

/-- Every scalar degree is the corresponding original heat-chaos term. -/
theorem coefficient_value (n : ℕ) : ∀ (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X),
    Proj n (N T x).val = I n (K (T : ℝ) hT x n) := by
  induction n with
  | zero => exact coefficient_zero μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis u
  | succ n ih =>
    intro T hT x
    exact coefficient_succ μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis u n T hT x ih

/-- The actual solution value class is the sum of the original heat chaos. -/
theorem noiseValue_eq (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :
    (N T x).val = WhiteSourceChaosSum.value μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis (T : ℝ) hT x := by
  have hs := ScalarChaosProjection.hasSum_projection_noise D basis (N T x)
  have hi := hs.congr_fun (fun n ↦
    (coefficient_value μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis u n T hT x).symm)
  exact hi.unique (WhiteSourceChaosSum.hasSum_value μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb D basis (T : ℝ) hT x)

theorem field_ae (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :
    (fun ω ↦ u.value ((T,x),ω)) =ᵐ[P]
      (fun ω ↦ WhiteChaosJointField.field μ p hp hn hmass hsym hCK r C hu hr hC
        β u₀ h₀ hb D basis (((T : ℝ),x),ω)) := by
  have he := (WhiteMildCompetitor.noiseValue_ae μ p hp D basis u₀ β u T x).symm
  rw [noiseValue_eq μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis u T hT x] at he
  exact he.trans (WhiteChaosJointField.field_ae μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb D basis (T : ℝ) hT x).symm

/-- Every solution agrees with the constructed field at each fixed parameter. -/
theorem field_nn_ae (T : ℝ≥0) (x : X) :
    (fun ω ↦ u.value ((T,x),ω)) =ᵐ[P]
      (fun ω ↦ WhiteChaosJointField.field μ p hp hn hmass hsym hCK r C hu hr hC
        β u₀ h₀ hb D basis (((T : ℝ),x),ω)) := by
  by_cases hT : 0 < (T : ℝ)
  · exact field_ae μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis u T hT x
  · have ht0 : T = 0 := by exact_mod_cast le_antisymm (le_of_not_gt hT) T.coe_nonneg
    subst T
    filter_upwards [WhiteMildCompetitor.initial_ae μ p hp D basis u₀ β u x] with ω hω
    exact hω.trans (WhiteChaosJointField.field_zero μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis x ω).symm

include hn hmass hsym hCK r C hu hr hC h₀ hb in
/-- Two solutions on the same original noise agree almost surely at each fixed parameter. -/
theorem unique (v : WhiteMildCompetitor.Solution μ p hp D basis u₀ β) (T : ℝ≥0) (x : X) :
    (fun ω ↦ u.value ((T,x),ω)) =ᵐ[P] (fun ω ↦ v.value ((T,x),ω)) :=
  (field_nn_ae μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis u T x).trans
    (field_nn_ae μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis v T x).symm

end BCCK.WhiteMildChaosCoefficients
