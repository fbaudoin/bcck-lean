module
public import BCCK.FundamentalKernel
public import BCCK.WhiteTensorAveraging
public import BCCK.HeatInitialProfile

/-! # Actual spatial integration of original white endpoint coefficients -/
@[expose] public section
open MeasureTheory Set UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
namespace BCCK.FundamentalSpatialScalar
open WhiteHeatChainRecursion PAM.OrderedWienerTensor
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  (p : ℝ → X → X → ℝ) (β : ℝ) (f : X → ℝ)

/-- The original endpoint chain integrates to the literal initial-profile chain. -/
theorem integral_chain (n : ℕ) (w : Fin n → ℝ × X) (T : ℝ) (hT : 0 < T) (x : X) :
    (∫ y, f y * chain p (fun s z ↦ p s z y) β n w T x ∂μ) =
      chain p (HeatInitialProfile.value μ p f) β n w T x := by
  induction n generalizing T x with
  | zero =>
    simp only [chain, HeatInitialProfile.value, ite_eq_left hT, HeatSpatialSmoothing.average]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun y ↦ mul_comm _ _))
  | succ n ih =>
    simp only [chain]
    split_ifs with hs
    · have he : (fun y ↦ f y * (β * p (T-(w (Fin.last n)).1) x (w (Fin.last n)).2 *
          chain p (fun s z ↦ p s z y) β n (fun i ↦ w i.castSucc)
            (w (Fin.last n)).1 (w (Fin.last n)).2)) =
        (fun y ↦ (β * p (T-(w (Fin.last n)).1) x (w (Fin.last n)).2) *
          (f y * chain p (fun s z ↦ p s z y) β n (fun i ↦ w i.castSucc)
            (w (Fin.last n)).1 (w (Fin.last n)).2)) := by funext y; ring
      rw [he, integral_const_mul, ih _ _ hs.1]
    · simp

variable (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1) (hf : MemLp f ∞ μ)

include hmass hf in
/-- Every original weighted endpoint-chain section is genuinely integrable. -/
theorem integrable_chain (n : ℕ) (w : Fin n → ℝ × X) (T : ℝ) (hT : 0 < T) (x : X) :
    Integrable (fun y ↦ f y * chain p (fun s z ↦ p s z y) β n w T x) μ := by
  induction n generalizing T x with
  | zero =>
    simpa only [chain, mul_comm] using HeatInitialProfile.integrable μ p hmass f hf T hT x
  | succ n ih =>
    simp only [chain]
    split_ifs with hs
    · have hh := (ih (fun i ↦ w i.castSucc) _ hs.1 (w (Fin.last n)).2).const_mul
        (β * p (T-(w (Fin.last n)).1) x (w (Fin.last n)).2)
      convert hh using 1
      funext y
      ring
    · simp


include hmass hf in
/-- Genuine spatial sections remain integrable after the finite source average. -/
theorem integrable_average (n : ℕ) (w : Fin n → ℝ × X) (T : ℝ) (hT : 0 < T)
    (x : X) : Integrable (fun y ↦ f y * WhiteTensorAveraging.scalarAverage n
      (FundamentalKernel.ordered p β T x y) w) μ := by
  classical
  have hi (q : Equiv.Perm (Fin n)) := integrable_chain μ p β f hmass hf n (w ∘ q) T hT x
  have hh := (integrable_finsetSum Finset.univ (fun q _ ↦ hi q)).const_mul
    ((n.factorial : ℝ)⁻¹)
  convert hh using 1
  funext y
  simp only [WhiteTensorAveraging.scalarAverage, FundamentalKernel.ordered_eq_chain]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

include hmass hf in
/-- Actual averaging commutes with the proved spatial integral in every degree. -/
theorem integral_average (n : ℕ) (w : Fin n → ℝ × X) (T : ℝ) (hT : 0 < T)
    (x : X) :
    (∫ y, f y * WhiteTensorAveraging.scalarAverage n
      (FundamentalKernel.ordered p β T x y) w ∂μ) =
      WhiteTensorAveraging.scalarAverage n
        (fun v ↦ chain p (HeatInitialProfile.value μ p f) β n v T x) w := by
  classical
  have hi (q : Equiv.Perm (Fin n)) := integrable_chain μ p β f hmass hf n (w ∘ q) T hT x
  calc
    _ = (n.factorial : ℝ)⁻¹ * ∑ q : Equiv.Perm (Fin n),
        ∫ y, f y * chain p (fun s z ↦ p s z y) β n (w ∘ q) T x ∂μ := by
      rw [← integral_finsetSum Finset.univ (fun q _ ↦ hi q), ← integral_const_mul]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro y
      simp only [WhiteTensorAveraging.scalarAverage, FundamentalKernel.ordered_eq_chain]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    _ = _ := by simp_rw [integral_chain μ p β f n _ T hT x]; rfl

end BCCK.FundamentalSpatialScalar
