module
public import BCCK.OriginalFormNormalContraction
public import BCCK.FormCapacityTail
public import BCCK.FormCapacityMeasure
/-! # Actual absolute-value tests for original-form capacity

The proved normal contraction constructs nonnegative genuine form tests for
absolute continuous superlevel sets, with the exact inverse-threshold norm bound.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
namespace BCCK.OriginalAbsoluteCapacityTest
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
local notation "con" => OriginalHeatContraction.norm_apply_le μ p hp hn hmass hsym r C hu s
local notation "sym" => OriginalHeatContraction.inner_operator μ p hp hn hmass hsym r C hu s
local notation "F" => OriginalHeatEnergy.Space μ p hp hn hmass hsym r C hu s
local notation "j" => OriginalHeatEnergy.inclusion μ p hp hn hmass hsym r C hu s
local notation "E" => OriginalHeatEnergy.energy μ p hp hn hmass hsym r C hu s
local notation "N" => DominatedKernelNormalContraction.normalMap μ
theorem abs_lipschitz : LipschitzWith 1 (fun a : ℝ ↦ |a|) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using abs_abs_sub_abs_le_abs_sub a b

def absolute (u : F) : F :=
  OriginalFormNormalContraction.contract μ p hp hn hmass hsym r C hu s
    (fun a : ℝ ↦ |a|) abs_lipschitz abs_zero u
local notation "Abs" => absolute μ p hp hn hmass hsym r C hu s

theorem absolute_ae (u : F) : (j (Abs u) : X → ℝ) =ᵐ[μ] fun x ↦ |(j u : X → ℝ) x| := by
  rw [absolute,OriginalFormNormalContraction.inclusion_contract]
  exact DominatedKernelNormalContraction.normalMap_ae μ _ abs_lipschitz abs_zero (j u)

theorem norm_absolute_le (u : F) : ‖Abs u‖ ≤ ‖u‖ :=
  OriginalFormNormalContraction.norm_contract_le μ p hp hn hmass hsym r C hu s
    (fun a : ℝ ↦ |a|) abs_lipschitz abs_zero u

def levelTest (u : F) (ε : ℝ) : F := Abs (ε⁻¹ • u)
local notation "test" => levelTest μ p hp hn hmass hsym r C hu s

theorem levelTest_ae (u : F) (f : X → ℝ) (he : (j u : X → ℝ) =ᵐ[μ] f)
    (ε : ℝ) (hε : 0 < ε) :
    (j (test u ε) : X → ℝ) =ᵐ[μ] fun x ↦ ε⁻¹ * |f x| := by
  have hs : (j (ε⁻¹ • u) : X → ℝ) =ᵐ[μ] fun x ↦ ε⁻¹ * f x := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul ε⁻¹ (j u),he] with x hx hy
    rw [hx]
    change ε⁻¹ * (j u : X → ℝ) x = ε⁻¹ * f x
    rw [hy]
  filter_upwards [absolute_ae μ p hp hn hmass hsym r C hu s (ε⁻¹ • u),hs] with x hx hy
  change (j (Abs (ε⁻¹ • u)) : X → ℝ) x = _
  rw [hx,hy,abs_mul,abs_of_pos (inv_pos.mpr hε)]

theorem norm_levelTest_le (u : F) (ε : ℝ) (hε : 0 < ε) :
    ‖test u ε‖ ≤ ε⁻¹ * ‖u‖ := by
  have h := norm_absolute_le μ p hp hn hmass hsym r C hu s (ε⁻¹ • u)
  simpa only [levelTest,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hε] using h

theorem levelTest_nonneg (u : F) (ε : ℝ) :
    ∀ᵐ x ∂μ, 0 ≤ (j (test u ε) : X → ℝ) x :=
  (absolute_ae μ p hp hn hmass hsym r C hu s (ε⁻¹ • u)).mono (fun x hx ↦ by
    change 0 ≤ (j (Abs (ε⁻¹ • u)) : X → ℝ) x
    rw [hx]
    exact abs_nonneg _)

theorem levelTest_admissible (u : F) (f : X → ℝ) (hf : Continuous f)
    (he : (j u : X → ℝ) =ᵐ[μ] f) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ x ∂μ.restrict {x | ε < |f x|}, 1 ≤ (j (test u ε) : X → ℝ) x := by
  have hU : IsOpen {x | ε < |f x|} := isOpen_lt continuous_const hf.abs
  filter_upwards [ae_restrict_of_ae (levelTest_ae μ p hp hn hmass hsym r C hu s u f he ε hε),
    ae_restrict_mem hU.measurableSet] with x hx hmem
  rw [hx]
  exact (one_le_inv_mul₀ hε).mpr hmem.le
end BCCK.OriginalAbsoluteCapacityTest
