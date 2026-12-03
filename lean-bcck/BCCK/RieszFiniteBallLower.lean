module
public import BCCK.RieszGaussianTest
public import BCCK.RieszBallTest
public import BCCK.OccupationConfinement
public import BCCK.SourceBallExitLower
public import BCCK.AbsolutePotentialScaling

/-! # Quantitative finite-time positive-order Gaussian ball test on the original flat solution -/

@[expose] public section
open MeasureTheory Set ProbabilityTheory Filter
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.RieszFiniteBallLower

variable {X A Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mA : MeasurableSpace A] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (P : X → Measure A) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ E : Set X, MeasurableSet E →
    (P x).real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (ℱ : Filtration ℝ≥0 mA) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (hc : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun t ↦ B t ω))
  (hstart : ∀ x, ∀ᵐ ω ∂P x, B 0 ω = x)
  (r dw c C : ℝ) (hdw : 1 < dw) (hc₀ : 0 < c) (hC : 0 < C)
  (hr₀ : 0 ≤ r) (γ : ℝ) (hγ : 0 < γ) (hγr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  (dh cV CV : ℝ) (hcV : 0 < cV) (hCV : 0 < CV) (hdim : dw*r=dh)
  (hvolL : ∀ x : X, ∀ R > 0, ENNReal.ofReal (cV*R^dh) ≤ μ (Metric.ball x R))
  (hvolU : ∀ x : X, ∀ R > 0, μ (Metric.ball x R) ≤ ENNReal.ofReal (CV*R^dh))
  {ν : Measure Ω} [ν.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω ν)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable)))

local notation "one" => (fun _ : X ↦ (1:ℝ))

local notation "ub" => SubGaussianKernelBounds.uniform_upper p r dw c C hc₀.le hC.le hu
local notation "Kr" => RieszKernel.kernel (2*γ) p
local notation "NN" => (memLp_top_of_bound aestronglyMeasurable_const 1
  (ae_of_all μ (fun _ ↦ norm_one.le)) : MemLp one ⊤ μ)
local notation "W" => fun β ↦ ColoredChaosJointField.field μ p k r C ub γ hγ hγr hC.le hD
  one measurable_const NN β D basis

include s hB hp hlaw hadapt hsmp hc hstart hdw hc₀ hC hr₀ hl hu hcV hCV hdim hvolL hvolU hD in
/-- The exact source positive-order finite-time lower bound for the constructed
flat field, with structural witnesses fixed before coupling and moment order. -/
theorem bound :
    ∃ δ A Cstar : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < A ∧ 0 < Cstar ∧
      ∀ β > 0, ∀ q > 1, ∀ (x : X) (R : ℝ), 0 < R → ∀ (η : ℝ), 0 < η →
        ∀ (T : ℝ≥0), 0 < T →
          δ*Real.exp ((T:ℝ)*(A*β*η*R^(2*γ*dw)-Cstar*R^(-dw)-
            Cstar*η^2*R^(dh+2*γ*dw)/(2*(q-1)))) ≤
            lpNorm (fun ω ↦ W β (((T:ℝ),x),ω)) (ENNReal.ofReal q) ν := by
  have hdw' : 0 < dw := zero_lt_one.trans hdw
  have hr : r = dh/dw := by rw [eq_div_iff hdw'.ne',mul_comm,hdim]
  have hdh : 0 < dh := by rw [← hdim]; exact mul_pos hdw' ((mul_pos two_pos hγ).trans hγr)
  have hl' (t : ℝ) (ht : 0 < t) (x y : X) : c*(t^(-dh/dw)*
      Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1))))) ≤ p t x y := by
    have h := hl t ht x y
    rw [hr] at h
    simpa only [neg_div,mul_assoc] using h
  have hu' (t : ℝ) (ht : 0 < t) (x y : X) : p t x y ≤ C*(t^(-dh/dw)*
      Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1))))) := by
    have h := hu t ht x y
    rw [hr] at h
    simpa only [neg_div,mul_assoc] using h
  obtain ⟨δ,Cexit,hδ,hδ1,hExit,hConf⟩ := SourceBallExitLower.source_bound μ p P ℱ B
    hadapt hsmp hc r dw c C hdw hc₀ hC hlaw hl hu hp k.nonneg dh cV CV hcV hr₀ hdim hvolL hvolU
  obtain ⟨A,Cnorm,hA,hCnorm,hBall⟩ := RieszBallTest.positive μ dh dw cV CV hdh hdw hcV hCV hvolL hvolU
    p k.measurable k.nonneg k.mass k.symmetric k.chapman c C hc₀ hC hl' hu' γ hγ
    (hr ▸ hγr)
  let Cstar := max Cexit Cnorm
  have hCstar : 0 < Cstar := hExit.trans_le (le_max_left _ _)
  refine ⟨δ,A,Cstar,hδ,hδ1,hA,hCstar,?_⟩
  intro β hβ q hq x R hR η hη T hT
  let ind := (Metric.ball x R).indicator (fun _ ↦ (1:ℝ))
  obtain ⟨hAd,_,hBelow,_,hNorm⟩ := hBall x R hR
  let φ : RieszSobolev.TestSpace μ γ p k.measurable := ⟨ind,hAd⟩
  let ψ : RieszSobolev.TestSpace μ γ p k.measurable := η • φ
  let J := RieszSobolev.embed μ γ p k.measurable
  have hScale : (ψ : X → ℝ) = fun y ↦ η*ind y := rfl
  let V := AdmissiblePotential.potential μ Kr (ψ : X → ℝ)
  have hdims : r*dw=dh := by rw [mul_comm,hdim]
  let M₀ := (Real.Gamma (2*γ))⁻¹*(1/(2*γ)+C*CV/(r-2*γ))*R^(2*γ*dw)
  have hM₀ : 0 ≤ M₀ := by
    unfold M₀
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos (mul_pos two_pos hγ)).le)
      (add_nonneg (div_nonneg zero_le_one (mul_pos two_pos hγ).le)
        (div_nonneg (mul_nonneg hC.le hCV.le) (sub_pos.mpr hγr).le)))
      (Real.rpow_nonneg hR.le _)
  have hAbs (z : X) : AdmissibleTests.absolutePotential μ Kr (ψ : X → ℝ) z ≤ ENNReal.ofReal (η*M₀) := by
    have hx := RieszBallPotential.upper μ dh CV hvolU p k.measurable k.nonneg k.mass
      r C dw (2*γ) hC ub (mul_pos two_pos hγ) hγr hdims hCV x R hR z
    rw [hScale,AbsolutePotentialScaling.nonnegative μ Kr (RieszKernel.measurable (2*γ) p k.measurable)
      ind (measurable_const.indicator measurableSet_ball) η hη.le,
      ENNReal.ofReal_mul hη.le]
    exact mul_le_mul' le_rfl hx
  have hVm : Measurable V := RieszTestHeatPairing.measurable_potential μ p k γ ψ
  have hVb (z : X) : ‖V z‖ ≤ η*M₀ :=
    (RieszTestHeatPairing.potential_bounds μ p k γ ψ (η*M₀) (mul_nonneg hη.le hM₀) hAbs z).2
  have hVlower (z : X) (hz : z ∈ Metric.ball x R) : A*η*R^(2*γ*dw) ≤ V z := by
    change _ ≤ AdmissiblePotential.potential μ Kr (ψ : X → ℝ) z
    rw [hScale]
    have he := congrFun (AdmissiblePotential.potential_smul μ (K := Kr) η ind) z
    change AdmissiblePotential.potential μ Kr (fun y ↦ η*ind y) z =
      η*AdmissiblePotential.potential μ Kr ind z at he
    rw [he,show A*η*R^(2*γ*dw) = η*(A*R^(2*γ*dw)) by ring]
    exact mul_le_mul_of_nonneg_left (hBelow z hz) hη.le
  have hNorm' : ‖J ψ‖^2 ≤ Cstar*η^2*R^(dh+2*γ*dw) := by
    change ‖J (η • φ)‖^2 ≤ _
    rw [map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    calc
      _ ≤ η^2*(Cnorm*R^(dh+2*γ*dw)) := mul_le_mul_of_nonneg_left hNorm (sq_nonneg _)
      _ = Cnorm*η^2*R^(dh+2*γ*dw) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
        (Real.rpow_nonneg hR.le _)
  have hOcc := OccupationConfinement.lower (P x) B hB ℱ hadapt (hc x) T x R V hVm
    (η*M₀) hVb β hβ.le (A*η*R^(2*γ*dw)) hVlower
  have hTest := RieszGaussianTest.lower μ p k hp s r C hC.le ub γ hγ hγr hD
    P B hB hlaw ℱ hadapt hsmp one measurable_const NN (ae_of_all μ (fun _ ↦ zero_le_one))
    β hβ.le T hT x (hstart x) D basis ψ (η*M₀) (mul_nonneg hη.le hM₀) hAbs q hq
  simp only [one_mul] at hTest
  let E := (T:ℝ)*‖J ψ‖^2/(2*(q-1))
  let G := (T:ℝ)*(Cstar*η^2*R^(dh+2*γ*dw))/(2*(q-1))
  have hDen : 0 < 2*(q-1) := by linarith
  have hCost : Real.exp (-G) ≤ Real.exp (-E) :=
    Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hNorm' T.coe_nonneg) hDen.le))
  have hm : δ*Real.exp (-Cstar*(T:ℝ)/R^dw) ≤ (P x).completion.real
      (BallKilledLaw.survives (P x) B x R T) := by
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hδ.le).trans (hConf x R hR T hT)
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hR.le _)
    exact mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left _ _)) T.coe_nonneg
  calc
    _ = Real.exp (-G)*(Real.exp (β*(T:ℝ)*(A*η*R^(2*γ*dw)))*
        (δ*Real.exp (-Cstar*(T:ℝ)/R^dw))) := by
      rw [mul_left_comm (Real.exp (β*(T:ℝ)*(A*η*R^(2*γ*dw)))) δ,
        mul_left_comm (Real.exp (-G)) δ,← Real.exp_add,← Real.exp_add]
      congr 2
      dsimp only [G]
      rw [Real.rpow_neg hR.le]
      ring
    _ ≤ Real.exp (-G)*(∫ a, Real.exp (β*∫ t in Ioo (0:ℝ) T, V (B t.toNNReal a)) ∂P x) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans hOcc)
        (Real.exp_pos _).le
    _ ≤ _ := (mul_le_mul_of_nonneg_right hCost (integral_nonneg (fun _ ↦ (Real.exp_pos _).le))).trans hTest
end BCCK.RieszFiniteBallLower
