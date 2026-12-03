module
public import BCCK.HeatSemigroupDataOfKernel
public import BCCK.SemigroupEnergyEstimates

/-! # The actual heat energy as a spatial difference integral -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.HeatDifferenceEnergy

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (K : X → X → ℝ) (hm : Measurable (Function.uncurry K))
  (hn : ∀ x y, 0 ≤ K x y) (hmass : ∀ x, ∫ y, K x y ∂μ = 1)
  (hsym : ∀ x y, K x y = K y x)
  (B : ℝ) (hb : ∀ x y, K x y ≤ B)

include hm hn hmass hsym in
/-- The actual difference square is product-integrable and exactly represents
twice the loss of the original Hilbert pairing in one heat step. -/
theorem difference_eq (f : Lp ℝ 2 μ) :
    Integrable (fun q : X × X ↦ K q.1 q.2 * (f q.1-f q.2)^2) (μ.prod μ) ∧
    (∫ q : X × X, K q.1 q.2 * (f q.1-f q.2)^2 ∂μ.prod μ) =
      2 * (‖f‖^2 - inner ℝ f (HeatL2Operator.operator μ K hm hn hmass B hb hsym f)) := by
  let F (q : X × X) := K q.1 q.2 * f q.1^2
  let G (q : X × X) := K q.1 q.2 * f q.2^2
  let H (q : X × X) := f q.1 * K q.1 q.2 * f q.2
  have hG : Integrable G (μ.prod μ) :=
    HeatL2Operator.integrable_square_kernel μ K hm hn hmass hsym f
  have hF : Integrable F (μ.prod μ) := by
    apply hG.swap.congr
    exact Eventually.of_forall (fun q ↦ by dsimp [F,G]; rw [hsym q.2 q.1])
  have hH : Integrable H (μ.prod μ) := HeatL2Semigroup.integrable_pair μ K hm hn hmass hsym f f
  have he : (fun q : X × X ↦ K q.1 q.2 * (f q.1-f q.2)^2) =
      (fun q ↦ (F q + G q) - 2*H q) := by funext q; dsimp [F,G,H]; ring
  have h1 : (∫ q, G q ∂μ.prod μ) = ‖f‖^2 := by
    rw [integral_prod _ hG, ← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
    calc
      _ = ∫ y, f y ^ 2 ∂μ := HeatL2Operator.integral_square_action μ K hm hn hmass hsym f
      _ = _ := by simp only [pow_two]
  have h2 : (∫ q, F q ∂μ.prod μ) = ‖f‖^2 := by
    rw [show F = fun q ↦ G q.swap by funext q; simp only [F,G,Prod.fst_swap,Prod.snd_swap,hsym q.2 q.1],
      integral_prod_swap]
    exact h1
  have h3 : (∫ q, H q ∂μ.prod μ) = inner ℝ f (HeatL2Operator.operator μ K hm hn hmass B hb hsym f) := by
    rw [integral_prod _ hH, PAM.L2Pairing.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [HeatL2Operator.operator_ae μ K hm hn hmass B hb hsym f] with x hx
    rw [hx, HeatL2Operator.action, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun y ↦ by dsimp [H]; ring)
  rw [he]
  refine ⟨(hF.add hG).sub (hH.const_mul 2), ?_⟩
  change (∫ q, (F + G) q - 2*H q ∂μ.prod μ) =
    2 * (‖f‖^2 - inner ℝ f (HeatL2Operator.operator μ K hm hn hmass B hb hsym f))
  rw [integral_sub (hF.add hG) (hH.const_mul 2)]
  change (∫ q, F q + G q ∂μ.prod μ) - (∫ q, 2 * H q ∂μ.prod μ) = _
  rw [integral_add hF hG, integral_const_mul,h2,h1,h3]
  ring

end BCCK.HeatDifferenceEnergy
