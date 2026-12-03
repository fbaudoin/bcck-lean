module
public import BCCK.ColoredWeightedCoefficient
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! # Genuine weighted original colored coefficient series

An actual summable uniform coefficient majorant follows from source damping.
Dominated Bochner summation retains every original spatial L¹ weight and the
same chosen original sample field, without finite total spatial measure.
-/
@[expose] public section
open MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace BCCK.WeightedCoefficientSeries
variable {X E : Type*} [MeasurableSpace X] (μ : Measure X)
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- A summable uniform norm majorant permits genuine weighted Bochner summation. -/
theorem hasSum_integral (f : ℕ → X → E) (g : X → E) (w : X → ℝ) (a : ℕ → ℝ)
    (hw : Integrable w μ) (ha : Summable a)
    (hf : ∀ n, Integrable (fun x ↦ w x • f n x) μ)
    (hb : ∀ n x, ‖f n x‖ ≤ a n)
    (hs : ∀ x, HasSum (fun n ↦ f n x) (g x)) :
    HasSum (fun n ↦ ∫ x, w x • f n x ∂μ) (∫ x, w x • g x ∂μ) := by
  apply hasSum_integral_of_dominated_convergence (fun n x ↦ ‖w x‖ * a n)
  · exact fun n ↦ (hf n).aestronglyMeasurable
  · intro n
    exact Filter.Eventually.of_forall (fun x ↦ (norm_smul (w x) (f n x)).le.trans
      (mul_le_mul_of_nonneg_left (hb n x) (norm_nonneg _)))
  · exact Filter.Eventually.of_forall (fun x ↦ ha.mul_left ‖w x‖)
  · simpa only [tsum_mul_left] using hw.norm.mul_const (∑' n, a n)
  · exact Filter.Eventually.of_forall (fun x ↦ (hs x).const_smul (w x))
end BCCK.WeightedCoefficientSeries

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredCoefficientSeries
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




local notation "Kers" => ColoredSourceChaosSum.kernels μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β
local notation "I" => HilbertWienerTransport.integral D basis

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- Source damping gives a summable norm majorant uniform over all original positions. -/
theorem exists_majorant (s : ℝ) (hs : 0 < s) :
    ∃ a : ℕ → ℝ, Summable a ∧ ∀ n y, ‖I n (Kers s hs y n)‖ ≤ a n := by
  obtain ⟨ρ,hρ,hκ⟩ := ColoredHeatDamping.exists_damping γ r C β 1 hD zero_lt_one
  have hρp : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
  let κ := ColoredHeatChainEnergy.lagConstant γ r C ρ β
  have hκ₀ : 0 ≤ κ :=
    ColoredHeatChainEnergy.lagConstant_nonneg r C γ hγ hγr hC β ρ hρp hD
  have hq : Real.sqrt κ < 1 := by
    apply (Real.sqrt_lt' zero_lt_one).mpr
    simpa only [one_pow] using hκ
  let a := fun n : ℕ ↦ Real.sqrt ((lpNorm u₀ ∞ μ)^2 * Real.exp (ρ*s)) * Real.sqrt κ ^ n
  have ha : Summable a :=
    (summable_geometric_of_lt_one (Real.sqrt_nonneg κ) hq).mul_left _
  refine ⟨a,ha,fun n y ↦ ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
    (pow_nonneg (Real.sqrt_nonneg _) _))).mp
  calc
    _ ≤ (lpNorm u₀ ∞ μ)^2 * κ^n * Real.exp (ρ*s) :=
      ColoredSourceChaosSum.norm_integral_sq_le μ p k r C hu γ hγ hγr hC hD
        u₀ h₀ hb β D basis ρ hρp s hs y n
    _ = (a n)^2 := by
      dsimp only [a]
      conv_rhs =>
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le),
          ← pow_mul, Nat.mul_comm n 2, pow_mul, Real.sq_sqrt hκ₀]
      ring

/-- Every original L¹ spatial weight retains the full actual source coefficient sum. -/
theorem hasSum_weighted_integral (s : ℝ) (hs : 0 < s)
    (w : X → ℝ) (hw : Integrable w μ) :
    HasSum (fun n ↦ ∫ y, w y • I n (Kers s hs y n) ∂μ)
      (∫ y, w y • ColoredSourceChaosSum.value μ p k r C hu γ hγ hγr hC hD
        u₀ h₀ hb β D basis s hs y ∂μ) := by
  obtain ⟨a,ha,hbnd⟩ := exists_majorant μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis s hs
  exact WeightedCoefficientSeries.hasSum_integral μ _ _ w a hw ha
    (fun n ↦ ColoredWeightedCoefficient.integrable_weighted_coefficient
      μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis s hs n w hw)
    hbnd (fun y ↦ ColoredSourceChaosSum.hasSum_value μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis s hs y)

/-- The actual full source chaos value has a Bochner-integrable weighted spatial curve. -/
theorem integrable_weighted_value (s : ℝ) (hs : 0 < s)
    (w : X → ℝ) (hw : Integrable w μ) :
    Integrable (fun y ↦ w y • ColoredSourceChaosSum.value μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis s hs y) μ := by
  obtain ⟨a,ha,hbnd⟩ := exists_majorant μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis s hs
  have hm := (ColoredChaosJointField.stronglyMeasurable_value μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis).comp_measurable
      (show Measurable (fun y : X ↦ (⟨(s,y),hs⟩ : ColoredChaosJointField.Parameter X)) by
        fun_prop)
  apply hw.smul_bdd (∑' n, a n) hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun y ↦
    (ColoredSourceChaosSum.hasSum_value μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis s hs y).norm_le_of_bounded ha.hasSum (fun n ↦ hbnd n y))
/-- The actual weighted full-value L² integral retains its literal chosen-field scalar integral. -/
theorem weighted_value_integral_ae (s : ℝ) (hs : 0 < s)
    (w : X → ℝ) (hmw : Measurable w) (hw : Integrable w μ) :
    (∫ y, w y • ColoredSourceChaosSum.value μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis s hs y ∂μ : Lp ℝ 2 P) =ᵐ[P]
      (fun ω ↦ ∫ y, w y * ColoredChaosJointField.field μ p k r C hu γ hγ hγr hC hD
        u₀ h₀ hb β D basis ((s,y),ω) ∂μ) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  apply FiniteL2IntegralRepresentative.integral_ae μ P _
    (fun q : X × Ω ↦ w q.1 * ColoredChaosJointField.field μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis ((s,q.1),q.2))
    (integrable_weighted_value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis s hs w hw)
  · have hm : Measurable (fun q : X × Ω ↦ ((s,q.1),q.2)) := by fun_prop
    exact (hmw.comp measurable_fst).mul
      ((ColoredChaosJointField.measurable_field μ p k r C hu γ hγ hγr hC hD
        u₀ h₀ hb β D basis).comp hm)
  · apply ae_of_all
    intro y
    have hf := ColoredChaosJointField.field_ae μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis s hs y
    filter_upwards [hf,Lp.coeFn_smul (w y)
      (ColoredSourceChaosSum.value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis s hs y)]
      with ω hf hw
    change (w y • ColoredSourceChaosSum.value μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis s hs y) ω = w y *
      ColoredSourceChaosSum.value μ p k r C hu γ hγ hγr hC hD
        u₀ h₀ hb β D basis s hs y ω at hw
    exact hw.trans (congrArg (w y * ·) hf.symm)
end BCCK.ColoredCoefficientSeries
