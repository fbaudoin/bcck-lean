module
public import BCCK.NormalContractionEnergy
public import BCCK.DominatedKernelMarginals

/-! # Actual kernel-operator finite-time Markov contraction

The original heat domination derives both joint marginals. Genuine cross
integrability identifies the quadratic expression of the actual L² kernel
operator, and all zero-preserving normal contractions decrease it. No target
form contraction or generator-domain stability premise is used.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProductSpace
noncomputable section
namespace BCCK.DominatedKernelNormalContraction
variable {X : Type*} [MeasurableSpace X]
  (μ : Measure X) [SFinite μ] (K : X → X → ℝ) (κ : Kernel X X) [IsFiniteKernel κ]
  (bound : ℝ) (hupper : ∀ x y, K x y ≤ bound)
  (hdom : ∀ x, κ x ≤ HeatL2Operator.rowMeasure μ K x)
  (hκmass : ∀ x, κ x Set.univ ≤ 1)
  (hK : Measurable (Function.uncurry K)) (hn : ∀ x y, 0 ≤ K x y)
  (hmass : ∀ x, (∫ y, K x y ∂μ) = 1) (hsym : ∀ x y, K x y = K y x)

local notation "T" => DominatedKernelL2.operator μ K κ bound hupper hdom hκmass hK hn hmass hsym
local notation "π" => μ ⊗ₘ κ
local notation "fst" => DominatedKernelMarginals.fst_le μ κ hκmass
local notation "snd" => DominatedKernelMarginals.snd_le μ κ K hK hn hmass hsym hdom

theorem inner_eq_cross (f : Lp ℝ 2 μ) :
    inner ℝ f (T f) = ∫ q, f q.1 * f q.2 ∂π := by
  rw [PAM.L2Pairing.inner_eq_integral_mul,
    Measure.integral_compProd (NormalContractionEnergy.integrable_cross μ π fst snd (Lp.memLp f))]
  simp only [integral_const_mul]
  apply integral_congr_ae
  filter_upwards [DominatedKernelL2.operator_ae μ K κ bound hupper hdom hκmass hK hn hmass hsym f]
    with x hx
  exact congrArg (fun a : ℝ ↦ f x * a) hx

theorem energy_eq (f : Lp ℝ 2 μ) :
    inner ℝ f f - inner ℝ f (T f) = NormalContractionEnergy.energy μ π f := by
  rw [inner_eq_cross]
  unfold NormalContractionEnergy.energy
  congr 1
  rw [PAM.L2Pairing.inner_eq_integral_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x ↦ by ring)

omit [SFinite μ] in
def normalMap (C : ℝ → ℝ) (hc : LipschitzWith 1 C) (hzero : C 0 = 0) (f : Lp ℝ 2 μ) :
    Lp ℝ 2 μ := (hc.comp_memLp hzero (Lp.memLp f)).toLp (C ∘ f)

omit [SFinite μ] in
theorem normalMap_ae (C : ℝ → ℝ) (hc : LipschitzWith 1 C) (hzero : C 0 = 0)
    (f : Lp ℝ 2 μ) : normalMap μ C hc hzero f =ᵐ[μ] C ∘ f :=
  MemLp.coeFn_toLp _

/-- Actual finite-time quadratic contraction for the genuine dominated-kernel L² operator. -/
theorem energy_normalMap_le (C : ℝ → ℝ) (hc : LipschitzWith 1 C) (hzero : C 0 = 0)
    (f : Lp ℝ 2 μ) :
    inner ℝ (normalMap μ C hc hzero f) (normalMap μ C hc hzero f) -
        inner ℝ (normalMap μ C hc hzero f) (T (normalMap μ C hc hzero f)) ≤
      inner ℝ f f - inner ℝ f (T f) := by
  rw [energy_eq, energy_eq]
  calc
    _ = NormalContractionEnergy.energy μ π (C ∘ f) :=
      NormalContractionEnergy.energy_congr μ π fst snd (normalMap_ae μ C hc hzero f)
    _ ≤ _ := NormalContractionEnergy.energy_comp_le μ π fst snd C hc hzero (Lp.memLp f)
end BCCK.DominatedKernelNormalContraction
