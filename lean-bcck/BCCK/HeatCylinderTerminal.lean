module

public import BCCK.HeatCylinderMarkov
public import BCCK.HeatInitialProfile

/-! # Original finite heat cylinders with an essentially bounded terminal observation -/

@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace BCCK.HeatCylinderTerminal
open HeatCylinderMarkov

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]

def duration (L : List (Step X)) : ℝ≥0 := (L.map (fun e ↦ (e.1 : ℝ≥0))).sum

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem duration_cons (e : Step X) (L : List (Step X)) :
    duration (e :: L) = (e.1 : ℝ≥0) + duration L := rfl

variable (μ : Measure X) (p : ℝ → X → X → ℝ)
  (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → Ω → X) (hB : ∀ u, Measurable (B u))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ s > 0, ∀ x y, 0 ≤ p s x y)
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (ℱ : Filtration ℝ≥0 mΩ) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)

include hadapt in
omit [SecondCountableTopology X] in
theorem measurable_sample_end (L : List (Step X)) (t : ℝ≥0) :
    Measurable[ℱ (t + duration L)] (sample B L t) := by
  induction L generalizing t with
  | nil => exact measurable_const
  | cons e L ih =>
    rcases e with ⟨s,f⟩
    rw [duration_cons, ← add_assoc]
    change Measurable[ℱ ((t+s) + duration L)]
      (fun ω ↦ f (B (t+s) ω) * sample B L (t+s) ω)
    exact ((f.continuous.measurable.comp (hadapt (t + s))).mono
      (ℱ.mono le_self_add) le_rfl).mul (ih (t+s))

def averageTerminal (s : ℝ≥0) (hs : 0 < s) (f : X → ℝ)
    (hf : Measurable f) (C : ℝ) (hC : ∀ z, ‖f z‖ ≤ C) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ ∫ η, f (B s η) ∂P x)
    (CompletedHeatStrongMarkov.continuous_average μ p P B hB hp hn hlaw s hs f hf C hC) C
    (CompletedStrongMarkovLimit.norm_average_le P B s f C hC)

def backwardWith (g : X →ᵇ ℝ) : List (Step X) → (X →ᵇ ℝ)
  | [] => g
  | (s,f) :: L => average μ p P B hB hp hn hlaw s (f * backwardWith g L)

include hadapt hsmp in
theorem integral_product_with (L : List (Step X)) (g : X →ᵇ ℝ)
    (x : X) (t : ℝ≥0) (w : Ω → ℝ)
    (hw : Measurable[ℱ t] w) (D : ℝ) (hD : 0 ≤ D) (hbw : ∀ ω, ‖w ω‖ ≤ D) :
    (∫ ω, w ω * (sample B L t ω * g (B (t + duration L) ω)) ∂P x) =
      ∫ ω, w ω * backwardWith μ p P B hB hp hn hlaw g L (B t ω) ∂P x := by
  induction L generalizing t w D with
  | nil => simp only [duration, List.map_nil, List.sum_nil, sample, add_zero, one_mul, backwardWith]
  | cons e L ih =>
    rcases e with ⟨s,f⟩
    let w' : Ω → ℝ := fun ω ↦ w ω * f (B (t+s) ω)
    have hw' : Measurable[ℱ (t+s)] w' :=
      (hw.mono (ℱ.mono le_self_add) le_rfl).mul (f.continuous.measurable.comp (hadapt _))
    have hb' : ∀ ω, ‖w' ω‖ ≤ D * ‖f‖ := by
      intro ω
      dsimp only [w']
      rw [norm_mul]
      exact mul_le_mul (hbw ω) (f.norm_coe_le_norm _) (norm_nonneg _) hD
    let F := f * backwardWith μ p P B hB hp hn hlaw g L
    calc
      _ = ∫ ω, w' ω * (sample B L (t+s) ω * g (B ((t+s) + duration L) ω)) ∂P x := by
        simp only [sample, duration_cons, ← add_assoc, w', mul_assoc]
      _ = ∫ ω, w' ω * backwardWith μ p P B hB hp hn hlaw g L (B (t+s) ω) ∂P x :=
        ih (t+s) w' hw' (D * ‖f‖) (mul_nonneg hD (norm_nonneg _)) hb'
      _ = ∫ ω, w ω * F (B (t+s) ω) ∂P x := by
        simp only [F, w', mul_apply, mul_assoc]
      _ = _ := (MarkovPastProduct.integral_product P ℱ B hsmp x t s s.2 F
        F.continuous.measurable ‖F‖ (norm_nonneg _) F.norm_coe_le_norm w hw D hbw).2.2

include hadapt hsmp in
theorem terminal_integral (L : List (Step X)) (s : ℝ≥0) (hs : 0 < s)
    (f : X → ℝ) (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ z, ‖f z‖ ≤ C)
    (x : X) (t : ℝ≥0) (w : Ω → ℝ)
    (hw : Measurable[ℱ t] w) (D : ℝ) (hD : 0 ≤ D) (hbw : ∀ ω, ‖w ω‖ ≤ D) :
    (∫ ω, w ω * (sample B L t ω * f (B (t + duration L + s) ω)) ∂P x) =
      ∫ ω, w ω * backwardWith μ p P B hB hp hn hlaw
        (averageTerminal μ p P B hB hp hn hlaw s hs f hf C hb) L (B t ω) ∂P x := by
  let w' : Ω → ℝ := fun ω ↦ w ω * sample B L t ω
  have hw' : Measurable[ℱ (t + duration L)] w' :=
    (hw.mono (ℱ.mono le_self_add) le_rfl).mul (measurable_sample_end B ℱ hadapt L t)
  have hb' : ∀ ω, ‖w' ω‖ ≤ D * bound L := by
    intro ω
    dsimp only [w']
    rw [norm_mul]
    exact mul_le_mul (hbw ω) (norm_sample B L t ω) (norm_nonneg _) hD
  have hm := (MarkovPastProduct.integral_product P ℱ B hsmp x (t + duration L) s hs
    f hf C hC hb w' hw' (D * bound L) hb').2.2
  calc
    _ = ∫ ω, w' ω * f (B (t + duration L + s) ω) ∂P x := by simp only [w', mul_assoc]
    _ = ∫ ω, w' ω * (∫ η, f (B s η) ∂P (B (t + duration L) ω)) ∂P x := hm
    _ = _ := by
      simpa only [averageTerminal, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
        w', mul_assoc] using integral_product_with μ p P B hB hp hn hlaw ℱ hadapt hsmp L
          (averageTerminal μ p P B hB hp hn hlaw s hs f hf C hb) x t w hw D hD hbw

/-! The original terminal value can be merely essentially bounded. -/
def boundedVersion (f : X → ℝ) (C : ℝ) (z : X) : ℝ := if ‖f z‖ ≤ C then f z else 0

omit [MetricSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem measurable_boundedVersion (f : X → ℝ) (hf : Measurable f) (C : ℝ) :
    Measurable (boundedVersion f C) :=
  hf.ite (measurableSet_le hf.norm measurable_const) measurable_const

omit [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem norm_boundedVersion (f : X → ℝ) (C : ℝ) (hC : 0 ≤ C) (x : X) :
    ‖boundedVersion f C x‖ ≤ C := by
  unfold boundedVersion
  split
  · assumption
  · simpa only [norm_zero] using hC

omit [MetricSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem boundedVersion_ae (f : X → ℝ) (hf : MemLp f ∞ μ) :
    boundedVersion f (lpNorm f ∞ μ) =ᵐ[μ] f := by
  filter_upwards [ae_le_lpNorm_exponent_top hf] with x hx
  exact ite_eq_left hx

variable (f : X → ℝ) (hf : Measurable f) (hfin : MemLp f ∞ μ)
local notation "f₁" => boundedVersion f (lpNorm f ∞ μ)

include hB hn hlaw hfin in
omit [MetricSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem boundedVersion_path_ae (x : X) (t : ℝ≥0) (ht : 0 < t) :
    (fun ω ↦ f₁ (B t ω)) =ᵐ[P x] fun ω ↦ f (B t ω) := by
  have he := HeatTransitionExpectation.law_eq μ (P x) (B t) (hB t)
    (p t) (hn t ht) x (hlaw t ht x)
  have hAC : Measure.map (B t) (P x) ≪ μ := by
    rw [he]
    exact withDensity_absolutelyContinuous _ _
  exact ae_eq_comp (hB t).aemeasurable (hAC.ae_eq (boundedVersion_ae μ f hfin))

def essentialAverage (s : ℝ≥0) (hs : 0 < s) : X →ᵇ ℝ :=
  averageTerminal μ p P B hB hp hn hlaw s hs f₁
    (measurable_boundedVersion f hf (lpNorm f ∞ μ))
    (lpNorm f ∞ μ) (norm_boundedVersion f _ lpNorm_nonneg)

include hfin in
theorem essentialAverage_apply (s : ℝ≥0) (hs : 0 < s) (x : X) :
    essentialAverage μ p P B hB hp hn hlaw f hf s hs x = HeatInitialProfile.value μ p f s x := by
  change (∫ ω, f₁ (B s ω) ∂P x) = _
  rw [integral_congr_ae (boundedVersion_path_ae μ p P B hB hn hlaw f hfin x s hs),
    HeatInitialProfile.value, ite_eq_left (show 0 < (s : ℝ) from hs), HeatSpatialSmoothing.average]
  have hK : Continuous (fun q : X × X ↦ p s q.1 q.2) := by
    simpa only [PositiveTimeHeat.zeroExtend_of_pos p (show 0 < (s : ℝ) from hs)] using
      PositiveTimeHeat.continuous_slice p hp s hs
  exact HeatTransitionExpectation.expectation μ (P x) (B s) (hB s) (p s)
    hK.measurable (hn s hs) x (hlaw s hs x) f hf

include hadapt hsmp hfin in
theorem terminal_integral_essential (L : List (Step X)) (s : ℝ≥0) (hs : 0 < s)
    (x : X) (t : ℝ≥0) (w : Ω → ℝ)
    (hw : Measurable[ℱ t] w) (D : ℝ) (hD : 0 ≤ D) (hbw : ∀ ω, ‖w ω‖ ≤ D) :
    (∫ ω, w ω * (sample B L t ω * f (B (t + duration L + s) ω)) ∂P x) =
      ∫ ω, w ω * backwardWith μ p P B hB hp hn hlaw
        (essentialAverage μ p P B hB hp hn hlaw f hf s hs) L (B t ω) ∂P x := by
  have htime : 0 < t + duration L + s := add_pos_of_nonneg_of_pos zero_le hs
  have hrep := boundedVersion_path_ae μ p P B hB hn hlaw f hfin x
    (t + duration L + s) htime
  calc
    _ = ∫ ω, w ω * (sample B L t ω * f₁ (B (t + duration L + s) ω)) ∂P x := by
      apply integral_congr_ae
      filter_upwards [hrep] with ω hω
      rw [hω]
    _ = _ := terminal_integral μ p P B hB hp hn hlaw ℱ hadapt hsmp L s hs f₁
      (measurable_boundedVersion f hf (lpNorm f ∞ μ))
      (lpNorm f ∞ μ) lpNorm_nonneg (norm_boundedVersion f _ lpNorm_nonneg) x t w hw D hD hbw

include hadapt hsmp hfin in
/-- The actual finite path expectation starts at its given original spatial point. -/
theorem terminal_expectation (L : List (Step X)) (s : ℝ≥0) (hs : 0 < s)
    (x : X) (hstart : ∀ᵐ ω ∂P x, B 0 ω = x) :
    (∫ ω, sample B L 0 ω * f (B (duration L + s) ω) ∂P x) =
      backwardWith μ p P B hB hp hn hlaw
        (essentialAverage μ p P B hB hp hn hlaw f hf s hs) L x := by
  have h := terminal_integral_essential μ p P B hB hp hn hlaw ℱ hadapt hsmp f hf hfin
    L s hs x 0 (fun _ ↦ 1) measurable_const 1 zero_le_one (fun _ ↦ by simp)
  simp only [one_mul, zero_add] at h
  refine h.trans ?_
  rw [integral_congr_ae (hstart.mono (fun ω hω ↦ congrArg
    (backwardWith μ p P B hB hp hn hlaw (essentialAverage μ p P B hB hp hn hlaw f hf s hs) L)
      hω)), integral_const, probReal_univ, one_smul]

/-- The outer step of the backward cylinder is the literal original heat-kernel integral. -/
theorem backwardWith_cons_eq (g : X →ᵇ ℝ) (L : List (Step X)) (s : {s : ℝ≥0 // 0 < s})
    (a : X →ᵇ ℝ) (x : X) :
    backwardWith μ p P B hB hp hn hlaw g ((s,a) :: L) x =
      ∫ y, p s x y * (a y * backwardWith μ p P B hB hp hn hlaw g L y) ∂μ := by
  let G := a * backwardWith μ p P B hB hp hn hlaw g L
  change (∫ ω, G (B s ω) ∂P x) = ∫ y, p s x y * G y ∂μ
  have hK : Continuous (fun q : X × X ↦ p s q.1 q.2) := by
    simpa only [PositiveTimeHeat.zeroExtend_of_pos p (show 0 < ((s : ℝ≥0) : ℝ) from s.2)] using
      PositiveTimeHeat.continuous_slice p hp s s.2
  exact HeatTransitionExpectation.expectation μ (P x) (B s) (hB s) (p s)
    hK.measurable (hn s s.2) x (hlaw s s.2 x) G G.continuous.measurable

end BCCK.HeatCylinderTerminal
