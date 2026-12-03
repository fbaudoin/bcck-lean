module
public import BCCK.WhiteGaussianTest
public import BCCK.WhiteBallTest
public import BCCK.OccupationConfinement
public import BCCK.SourceBallExitLower

/-! # Quantitative finite-time white ball test on the original flat solution -/

@[expose] public section
open MeasureTheory Set ProbabilityTheory Filter
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteFiniteBallLower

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
  (hr₀ : 0 ≤ r) (hr : r < 1)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  (dh cV CV : ℝ) (hcV : 0 < cV) (hCV : 0 < CV) (hdim : dw*r=dh)
  (hvolL : ∀ x : X, ∀ R > 0, ENNReal.ofReal (cV*R^dh) ≤ μ (Metric.ball x R))
  (hvolU : ∀ x : X, ∀ R > 0, μ (Metric.ball x R) ≤ ENNReal.ofReal (CV*R^dh))
  {ν : Measure Ω} [ν.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω ν)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

local notation "one" => (fun _ : X ↦ (1:ℝ))

include s hB hp hlaw hadapt hsmp hc hstart hdw hc₀ hC hr₀ hr hl hu hcV hCV hdim hvolL hvolU in
/-- The white case of the source finite-time Gaussian ball test, with structural
confinement constants before every coupling and every real moment order. -/
theorem bound :
    ∃ δ Cexit : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < Cexit ∧
      ∀ (β : ℝ), 0 < β → ∀ (v : WhiteMildCompetitor.Solution μ p k.measurable D basis one β),
        ∀ (q : ℝ), 1 < q → ∀ (x : X) (R : ℝ), 0 < R → ∀ (η : ℝ), 0 < η →
        ∀ (T : ℝ≥0), 0 < T →
          δ*Real.exp ((T:ℝ)*(β*η-Cexit/R^dw-CV*η^2*R^dh/(2*(q-1)))) ≤
            lpNorm (fun ω ↦ v.value ((T,x),ω)) (ENNReal.ofReal q) ν := by
  obtain ⟨δ,Cexit,hδ,hδ1,hE,hExit⟩ := SourceBallExitLower.source_bound μ p P ℱ B
    hadapt hsmp hc r dw c C hdw hc₀ hC hlaw hl hu hp k.nonneg dh cV CV hcV hr₀ hdim hvolL hvolU
  refine ⟨δ,Cexit,hδ,hδ1,hE,?_⟩
  intro β hβ v q hq x R hR η hη T hT
  let ind := (Metric.ball x R).indicator (fun _ ↦ (1:ℝ))
  let ψ : X → ℝ := fun y ↦ η*ind y
  let I := WhiteBallTest.indicator μ dh CV hvolU x R hR
  let U := η • I
  have hI := WhiteBallTest.coe_ae μ dh CV hvolU x R hR
  have hRep : (fun y ↦ U y) =ᵐ[μ] ψ := by
    filter_upwards [Lp.coeFn_smul η I,hI] with y hy hy'
    change U y = η*I y at hy
    rw [hy,hy']
  have hL : MemLp ψ 2 μ := (Lp.memLp U).ae_eq hRep
  have hU : hL.toLp ψ = U := Lp.ext ((MemLp.coeFn_toLp hL).trans hRep.symm)
  have hNorm : ‖hL.toLp ψ‖^2 ≤ CV*η^2*R^dh := by
    rw [hU,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    calc
      _ ≤ η^2*(CV*R^dh) :=
        mul_le_mul_of_nonneg_left (WhiteBallTest.estimates μ dh CV hCV hvolU x R hR).2.2 (sq_nonneg _)
      _ = _ := by ring
  have hψ : Measurable ψ := measurable_const.mul (measurable_const.indicator measurableSet_ball)
  have hBound (y : X) : ‖ψ y‖ ≤ η := by
    by_cases hy : y ∈ Metric.ball x R
    · simp only [ψ,ind,indicator_of_mem hy,mul_one,Real.norm_of_nonneg hη.le,le_refl]
    · simp only [ψ,ind,indicator_of_notMem hy,mul_zero,norm_zero,hη.le]
  have hOcc := OccupationConfinement.lower (P x) B hB ℱ hadapt (hc x) T x R ψ hψ η hBound β hβ.le η
    (fun y hy ↦ by simp only [ψ,ind,indicator_of_mem hy,mul_one,le_refl])
  have hu₁ := SubGaussianKernelBounds.uniform_upper p r dw c C hc₀.le hC.le hu
  have ht := WhiteGaussianTest.lower μ p k s P B hB hp hlaw ℱ hadapt hsmp r C hu₁ hr hC.le
    β one measurable_const (memLp_top_of_bound aestronglyMeasurable_const 1 (ae_of_all μ (fun _ ↦ norm_one.le)))
    (ae_of_all μ (fun _ ↦ zero_le_one)) D basis T (NNReal.coe_pos.mpr hT) x (hstart x)
    ψ hψ hL η hη.le hBound v q hq
  simp only [one_mul] at ht
  have hDen : 0 < 2*(q-1) := by linarith
  let A := (T:ℝ)*(CV*η^2*R^dh)/(2*(q-1))
  let E := (T:ℝ)*‖hL.toLp ψ‖^2/(2*(q-1))
  have hcost : Real.exp (-A) ≤ Real.exp (-E) :=
    Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hNorm T.coe_nonneg) hDen.le))
  have hm := hExit x R hR T hT
  have hm' : δ*Real.exp (-Cexit*(T:ℝ)/R^dw) ≤ (P x).completion.real
      (BallKilledLaw.survives (P x) B x R T) := hm
  calc
    _ = Real.exp (-A)*(Real.exp (β*(T:ℝ)*η)*(δ*Real.exp (-Cexit*(T:ℝ)/R^dw))) := by
      rw [mul_left_comm (Real.exp (β*(T:ℝ)*η)) δ, mul_left_comm (Real.exp (-A)) δ,
        ← Real.exp_add, ← Real.exp_add]
      congr 2
      dsimp only [A]
      ring
    _ ≤ Real.exp (-A)*(∫ a, Real.exp (β*∫ t in Ioo (0:ℝ) T, ψ (B t.toNNReal a)) ∂P x) :=
      mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hm' (Real.exp_pos _).le).trans hOcc) (Real.exp_pos _).le
    _ ≤ _ := (mul_le_mul_of_nonneg_right hcost (integral_nonneg (fun _ ↦ (Real.exp_pos _).le))).trans ht
end BCCK.WhiteFiniteBallLower
