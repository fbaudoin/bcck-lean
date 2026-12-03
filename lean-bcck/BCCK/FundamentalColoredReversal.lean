module
public import BCCK.FundamentalColoredHalf
public import BCCK.FundamentalTimeHalf
public import BCCK.FiniteJointCovariance
public import BCCK.FundamentalWhiteJoint

/-! # Reversal of the original colored spatial energy in every time section -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.FundamentalColoredReversal
open ColoredHeatChainMeasure

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
  (p : ℝ → X → X → ℝ) (β : ℝ)
  (hp : Measurable (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2))

def sectionEnergy (n : ℕ) (T : ℝ) (x y : X) (s : Fin n → ℝ) : ℝ≥0∞ :=
  AdmissibleTests.energy (FiniteProductL2Tensor.tupleMeasure μ n)
    (FiniteFactorKernel.kernel (K := K) n)
    (fun w ↦ separatedChain p (fun r z ↦ p r z y) β n T x (s,w))

include hK hp in
theorem measurable_sectionEnergy (n : ℕ) (T : ℝ) (x y : X) :
    Measurable (sectionEnergy μ p β (K := K) n T x y) := by
  let Φ := fun q : (Fin n → ℝ) × (Fin n → X) ↦
    separatedChain p (fun r z ↦ p r z y) β n T x q
  have hΦ : Measurable Φ := by
    simp_rw [Φ,separatedChain, ← FundamentalKernel.ordered_eq_chain]
    let a : ℝ × (X × X) := (T,x,y)
    have h : Measurable (fun q : (Fin n → ℝ) × (Fin n → X) ↦
        fun i : Fin n ↦ (q.1 i,q.2 i)) := Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    exact (FundamentalWhiteJoint.measurable_ordered p β hp n).comp
      ((measurable_const (a := a)).prodMk h)
  exact JointCovarianceEnergy.measurable_section_energy _
    (FiniteFactorKernel.measurable_kernel hK n) hΦ

include hK hp in
theorem sectionEnergy_reverse (hsym : ∀ t x y, p t x y = p t y x)
    (n : ℕ) (T : ℝ) (x y : X) (s : Fin n → ℝ) :
    sectionEnergy μ p β (K := K) n T y x (fun i ↦ T-s i.rev) =
      sectionEnergy μ p β (K := K) n T x y s := by
  let e := FiniteProductL2Tensor.coordinatePermutation (X := X) (Fin.revPerm (n := n))
  let G := fun w : Fin n → X ↦ separatedChain p (fun r z ↦ p r z x) β n T y
    ((fun i ↦ T-s i.rev),w)
  have hG : Measurable G := by
    simp_rw [G, separatedChain, ← FundamentalKernel.ordered_eq_chain]
    let a : ℝ × (X × X) := (T,y,x)
    have ht : Measurable (fun w : Fin n → X ↦ fun i : Fin n ↦ (T-s i.rev,w i)) :=
      Measurable.of_eval fun i ↦ measurable_const.prodMk (measurable_pi_apply i)
    exact (FundamentalWhiteJoint.measurable_ordered p β hp n).comp
      ((measurable_const (a := a)).prodMk ht)
  have he : (fun w ↦ G (e w)) = fun w ↦ separatedChain p (fun r z ↦ p r z y) β n T x (s,w) := by
    funext w
    simp_rw [G, separatedChain, ← FundamentalKernel.ordered_eq_chain]
    have h := FundamentalKernel.ordered_reverse p hsym β T x y (fun i ↦ (s i,w i))
    have he (i : Fin n) : e w i = w i.rev := by
      simp only [e,FiniteProductL2Tensor.coordinatePermutation_apply,Function.comp_apply,
        Fin.revPerm_symm,Fin.revPerm_apply]
    simp_rw [he]
    change FundamentalKernel.ordered p β T y x
      (FundamentalTimeReversal.reverse T (fun i ↦ (s i,w i))) = _
    exact h
  unfold sectionEnergy
  change AdmissibleTests.energy _ _ G = _
  rw [← JointCovarianceTests.energy_transport _ (FiniteFactorKernel.measurable_kernel hK n) e
    (FiniteProductL2Tensor.measurePreserving_permutation μ Fin.revPerm)
    (FiniteJointCovariance.kernel_permutation n Fin.revPerm) hG, he]

include hK hp in
theorem energy_le_halves (hsym : ∀ t x y, p t x y = p t y x)
    (n : ℕ) (T : ℝ) (x y : X) :
    FundamentalColoredHalf.energy μ p β (K := K) (n+1) T x y ≤
      FundamentalColoredHalf.lateEnergy μ p β (K := K) n T x y +
      FundamentalColoredHalf.lateEnergy μ p β (K := K) n T y x := by
  let F := sectionEnergy μ p β (K := K) (n+1) T x y
  let G := sectionEnergy μ p β (K := K) (n+1) T y x
  have hF := measurable_sectionEnergy μ hK p β hp (n+1) T x y
  have hG := measurable_sectionEnergy μ hK p β hp (n+1) T y x
  have hzero (s : Fin (n+1) → ℝ) (hs : ¬HeatChaosKernel.chronological s T) : F s = 0 := by
    have h : (fun w ↦ separatedChain p (fun r z ↦ p r z y) β (n+1) T x (s,w)) =
        (0 : (Fin (n+1) → X) → ℝ) := by
      funext w
      rw [separatedChain, ← FundamentalKernel.ordered_eq_chain]
      exact ite_eq_right hs
    unfold F sectionEnergy
    rw [h,AdmissibleTests.energy_zero]
  exact FundamentalTimeHalf.half_bound T n F G hF hG hzero
    (sectionEnergy_reverse μ hK p β hp hsym (n+1) T x y)

end BCCK.FundamentalColoredReversal
