module
public import BCCK.GasketHolderTransport

/-! # Original white and positive-color gasket PAM Hölder modifications -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section
set_option maxHeartbeats 2200000

namespace BCCK.GasketCanonicalHolder
open GasketDilationSpace GasketNormalizedMeasure GasketDimensions GasketHolderInputs

local notation "μ" => normalized
local notation "p" => GasketCanonicalHeat.kernel
local notation "r" => (hausdorff/walk)
local notation "q" => (1/(walk-1))
local notation "κ" => (walk-hausdorff)
local notation "H" => GasketSourceHeatData.kernelProperties
local notation "sdata" => GasketSourceHeatData.semigroupData
local notation "T" => HolderExhaustion.Domain Space

local instance : SigmaFinite normalized := GasketNormalizedMeasure.sigmaFinite

/-- Fixed positive heat comparison constants for the canonical gasket kernel. -/
def lowerConstant : ℝ := heat_bounds.choose

def upperConstant : ℝ := heat_bounds.choose_spec.choose

theorem bound_spec :
    0 < lowerConstant ∧ 0 < upperConstant ∧
      (∀ t > 0, ∀ x y : Space, lowerConstant*t^(-r)*
        Real.exp (-(upperConstant*(dist x y^walk/t)^q)) ≤ p t x y) ∧
      (∀ t > 0, ∀ x y : Space, p t x y ≤ upperConstant*t^(-r)*
        Real.exp (-(lowerConstant*(dist x y^walk/t)^q))) :=
  heat_bounds.choose_spec.choose_spec

theorem heat_uniform (t : ℝ) (ht : 0 < t) (x y : Space) :
    p t x y ≤ upperConstant*t^(-r) :=
  SourceHeatAbsoluteTimeDifference.uniform_upper p r walk q lowerConstant upperConstant
    bound_spec.1 bound_spec.2.1 bound_spec.2.2.2 t ht x y

theorem ratio_lt_one : r < 1 := (div_lt_one positive_walk).mpr hausdorff_lt_walk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] {ι : Type*}
  (β : ℝ) (f : Space → ℝ) (hf : Measurable f) (hfb : MemLp f ∞ μ)

/-- The actual canonical white convolution has all strict logarithmic source
orders on the original intrinsic gasket cylinders. -/
theorem white_modification (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
    (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ)) :
    GasketHolderTransport.property P 0 (fun (s : T) ω ↦ WhiteChaosConvolution.coefficient
      μ p (H).measurable (H).nonneg (H).mass (H).symmetric (H).chapman r upperConstant
      (fun t ht x ↦ heat_uniform t ht x x) ratio_lt_one bound_spec.2.1.le β f hf hfb
      D basis (((s.1:ℝ),ω),s.2)) := by
  let : ProperSpace Space := GasketProperness.euclidean_proper
  obtain ⟨a,b,ha,hb,hvolL,hvolU⟩ := ahlfors
  obtain ⟨W,hW,hWeak⟩ := weakBakryEmery
  apply GasketHolderTransport.of_euclidean
  exact SourceWhiteHolder.exists_modification μ GasketInfinitePaths.zero hausdorff walk a b
    positive_hausdorff positive_walk hausdorff_lt_walk ha hvolL hvolU p H sdata q lowerConstant
    upperConstant time_exponent_pos bound_spec.1 bound_spec.2.1 bound_spec.2.2.1 bound_spec.2.2.2
    κ W kappa_range.1 kappa_range.2 hW hWeak β f hf hfb D basis

theorem positive_orders (α : ℝ) (hα : 0 < α) (hαmax : α < Real.log 3/(2*Real.log 5)) :
    2*α < r ∧ 0 < 1+2*α-r := by
  have ha := (admissible_iff α).mpr ⟨hα.le,hαmax⟩
  have hh := (Parameters.admissible_iff positive_walk).mp ha
  exact ⟨hh.2.1,sub_pos.mpr hh.2.2⟩

/-- The actual canonical positive-order convolution has all strict logarithmic
source orders for the exact admissible positive range. -/
theorem colored_modification (α : ℝ) (hα : 0 < α) (hαmax : α < Real.log 3/(2*Real.log 5))
    (D : IsonormalData.Data (RieszSobolev.Sobolev μ α p (H).measurable) Ω P)
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ α p (H).measurable))) :
    GasketHolderTransport.property P α (fun (s : T) ω ↦ ColoredChaosConvolution.coefficient
      μ p H r upperConstant heat_uniform α hα (positive_orders α hα hαmax).1
      bound_spec.2.1.le (positive_orders α hα hαmax).2 f hf hfb β D basis (((s.1:ℝ),ω),s.2)) := by
  let : ProperSpace Space := GasketProperness.euclidean_proper
  obtain ⟨a,b,ha,hb,hvolL,hvolU⟩ := ahlfors
  obtain ⟨W,hW,hWeak⟩ := weakBakryEmery
  apply GasketHolderTransport.of_euclidean
  exact SourceColoredHolder.exists_modification μ GasketInfinitePaths.zero hausdorff walk a b
    positive_hausdorff positive_walk ha hvolL hvolU p H sdata q lowerConstant upperConstant
    time_exponent_pos bound_spec.1 bound_spec.2.1 bound_spec.2.2.1 bound_spec.2.2.2
    α hα (positive_orders α hα hαmax).1 (positive_orders α hα hαmax).2
    κ W kappa_range.1 kappa_range.2 hW hWeak β f hf hfb D basis

end BCCK.GasketCanonicalHolder
