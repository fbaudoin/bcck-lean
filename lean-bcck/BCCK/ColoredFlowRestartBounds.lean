module
public import BCCK.ColoredCompositionAE

/-! Uniform second moments for the actual two fields used in source flow composition. -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredFlowRestartBounds
open FundamentalWhiteJoint

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p
    heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p
    heat.measurable)))

local notation "Z" => FundamentalColoredInterval.field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "σ" => HeatProfileDilation.scale (1/(dw-1)) (c/2) C

/-- The finite-window bound is uniform arbitrarily close to the positive restart time. -/
theorem second_moments (b a B : ℝ) (hb : 0 ≤ b) (ha : b < a) (_hB : a < B) (y : X) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (t : ℝ) (ht : t ∈ Ioc a B), ∀ x : X,
      let F := fun ω ↦ Z b hb (⟨(t-b,(x,y)),sub_pos.mpr (ha.trans ht.1)⟩,ω)
      let G := fun ω ↦ ∫ z, Z a (hb.trans ha.le) (⟨(t-a,(x,z)),sub_pos.mpr ht.1⟩,ω) *
        Z b hb (⟨(a-b,(z,y)),sub_pos.mpr ha⟩,ω) ∂μ
      MemLp F 2 P ∧ MemLp G 2 P ∧ (∫ ω, F ω ^ 2 ∂P) ≤ L ∧ (∫ ω, G ω ^ 2 ∂P) ≤ L := by
  obtain ⟨A,E,hA,hE,hMom⟩ := FundamentalColoredInterval.moment μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis 2 (by norm_num)
  have hσ : 0 < σ := HeatProfileDilation.scale_pos (1/(dw-1)) (c/2) C (by positivity) hC
  let H := A*Real.exp (E*(B-b))*(C*(σ*(a-b))^(-r))
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  refine ⟨H^2,sq_nonneg _,?_⟩
  intro t ht x
  let F := fun ω ↦ Z b hb (⟨(t-b,(x,y)),sub_pos.mpr (ha.trans ht.1)⟩,ω)
  let w : Parameter X := ⟨(t-b,(x,y)),sub_pos.mpr (ha.trans ht.1)⟩
  have h0 := hMom b hb w
  have hF : MemLp F 2 P := by
    simpa only [F,w,ENNReal.ofReal_ofNat] using h0.1
  have hnorm : lpNorm F 2 P ≤ H := by
    have h2 : lpNorm F 2 P ≤ A*Real.exp (E*(t-b))*p (σ*(t-b)) x y := by
      simpa only [F,w,ENNReal.ofReal_ofNat] using h0.2
    have hrow := FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu (σ*(t-b))
      (mul_pos hσ (sub_pos.mpr (ha.trans ht.1))) x y
    have hz : 0 ≤ r := (lt_trans (by positivity : 0 < 2*γ) h2γr).le
    have hc' : p (σ*(t-b)) x y ≤ C*(σ*(a-b))^(-r) :=
      hrow.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (mul_pos hσ (sub_pos.mpr ha))
          (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.1.le b) hσ.le) (neg_nonpos.mpr hz)) hC.le)
    have hExp : Real.exp (E*(t-b)) ≤ Real.exp (E*(B-b)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 b) hE.le)
    refine h2.trans ?_
    apply mul_le_mul (mul_le_mul_of_nonneg_left hExp hA.le) hc'
    · exact heat.nonneg (σ*(t-b)) (mul_pos hσ (sub_pos.mpr (ha.trans ht.1))) x y
    · positivity
  have hExact : (∫ ω, F ω ^ 2 ∂P) = lpNorm F 2 P ^ 2 := by
    let f := hF.toLp F
    have h := integral_congr_ae (hF.coeFn_toLp.mono (fun _ h ↦ congrArg (fun z : ℝ ↦ z ^ 2) h))
    calc
      _ = ∫ ω, f ω ^ 2 ∂P := h.symm
      _ = ‖f‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        simp only [RCLike.inner_apply, conj_trivial, pow_two]
      _ = _ := by rw [Lp.norm_toLp]; rfl
  have hbound : (∫ ω, F ω ^ 2 ∂P) ≤ H ^ 2 := by
    rw [hExact]
    exact pow_le_pow_left₀ lpNorm_nonneg hnorm _
  have hEq := (ColoredCompositionAE.interval μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b a t hb ha ht.1 x y).2
  exact ⟨hF,hF.ae_eq hEq,hbound,
    (integral_congr_ae (hEq.mono (fun _ h ↦ congrArg (fun z : ℝ ↦ z ^ 2) h))).ge.trans hbound⟩

end BCCK.ColoredFlowRestartBounds
