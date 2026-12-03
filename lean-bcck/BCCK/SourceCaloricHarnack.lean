module

public import BCCK.SourceCaloricMinorizationOscillation
public import BCCK.CaloricAverageAbsorption
public import BCCK.HarnackMinorantScale

/-! # Parabolic Harnack for the original standing form and heat kernel -/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1800000
namespace BCCK.SourceCaloricHarnack
open CaloricWindowBounds ParabolicHarnackCylinders SourceDirichletFormContract
open HarnackGrowingWindows HarnackPowerTime

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (hc : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun s : ℝ≥0 ↦ B s ω))
  (r dw c C : ℝ) (hdw : 1 < dw) (hcv : 0 < c) (hCv : 0 < C)
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (hlower : ∀ s > 0, ∀ x y,
    c * s ^ (-r) * Real.exp (-(C * (dist x y ^ dw / s) ^ (1 / (dw - 1)))) ≤ p s x y)
  (hupper : ∀ s > 0, ∀ x y,
    p s x y ≤ C * s ^ (-r) * Real.exp (-(c * (dist x y ^ dw / s) ^ (1 / (dw - 1)))))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})

  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x)
  (s : SourceHeatKernelProperties.SemigroupData μ p)

variable
  (hr : 0 ≤ r)
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hm : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t^(-r))
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (j : V →L[ℝ] Lp ℝ 2 μ) (hDir : Dirichlet μ j) (hReg : Regular μ j)
  (hLoc : StronglyLocal μ j)
  (hAssoc : ∀ f a : Lp ℝ 2 μ, (f,a) ∈ s.generator.graph ↔ ClosedFormAssociation.WeakGraph j f a)
  [CompleteSpace X]
  (dh cV CV : ℝ) (hcV : 0 < cV)
  (hvolL : ∀ x : X, ∀ a > 0, ENNReal.ofReal (cV*a^dh) ≤ μ (Metric.ball x a))
  (hvolU : ∀ x : X, ∀ a > 0, μ (Metric.ball x a) ≤ ENNReal.ofReal (CV*a^dh))
  (hdim : dw*r = dh)

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hsym hr hn hm hu
  hDir hReg hLoc hAssoc hcV hvolL hvolU hdim in
/-- The original killed-kernel bounds and original form comparison give
the weak parabolic Harnack inequality at the source walk-dimension scale. -/
theorem exists_parameters (hdw₁ : 1 ≤ dw) :
    let : ProperSpace X := AhlforsProper.properSpace μ dh cV CV hcV hvolL hvolU
    let : Measure.IsOpenPosMeasure μ := HeatKernelPointwise.openPos_of_lower μ dh cV hcV hvolL
    ∃ H : Parameters, WeakHarnack μ (OriginalWeakCaloricFamily.family μ j hReg hDir.markov hLoc) H dw := by
  let : ProperSpace X := AhlforsProper.properSpace μ dh cV CV hcV hvolL hvolU
  let : Measure.IsOpenPosMeasure μ := HeatKernelPointwise.openPos_of_lower μ dh cV hcV hvolL
  let cal := OriginalWeakCaloricFamily.family μ j hReg hDir.markov hLoc
  have hdw₀ : 0 < dw := zero_lt_one.trans hdw
  have hdh : 0 ≤ dh := hdim ▸ mul_nonneg hdw₀.le hr
  obtain ⟨α,hα,_,hKernel⟩ := SourceBallHuntNearDiagonal.lower_bound μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper hp hr
  obtain ⟨δ,θ,hδ,hδ₁,hθ,hθ₁,hStep⟩ := SourceCaloricMinorizationOscillation.contraction
    μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp hsym s hr hn hm hu
    j hDir hReg hLoc hAssoc dh cV CV hcV hvolL hvolU hdim
  let B₀ : ℝ := (2:ℝ)^dh
  have hB₁ : 1 ≤ B₀ := Real.one_le_rpow (by norm_num) hdh
  have hB₀ : 0 < B₀ := zero_lt_one.trans_le hB₁
  obtain ⟨k,hθk,_,hprod⟩ := CaloricOscillationIteration.exists_absorbing_power θ B₀ hθ hθ₁
  have hθk₁ : θ^k < 1 := (le_mul_of_one_le_right hθk.le hB₁).trans_lt hprod
  let ζ := δ^k
  have hζ : 0 < ζ := pow_pos hδ _
  have hζ₁ : ζ ≤ 1 := pow_le_one₀ hδ.le hδ₁.le
  let A₀ := (c/2)*Real.exp (-C)
  have hA₀ : 0 < A₀ := mul_pos (half_pos hcv) (Real.exp_pos _)
  let K₀ := A₀*(6*3^dw)^(-r)
  have hK₀ : 0 < K₀ := mul_pos hA₀ (Real.rpow_pos_of_pos (by positivity) _)
  let V₀ := cV*(ζ/4)^dh
  have hV₀ : 0 < V₀ := mul_pos hcV (Real.rpow_pos_of_pos (by positivity) _)
  let D := 1-θ^k*B₀
  have hD : 0 < D := sub_pos.mpr hprod
  let factor := 1/(K₀*V₀*D)
  have hfactor : 0 < factor := one_div_pos.mpr (mul_pos (mul_pos hK₀ hV₀) hD)
  let H := HarnackPowerTime.parameters dw α factor hdw₀ hα hfactor
  change ∃ H : Parameters, WeakHarnack μ cal H dw
  refine ⟨H,?_⟩
  intro T z R hR u hCal hBound hNonneg
  let L := (3*R)^dw
  let base := T-6*L
  let IFull := Ioo base T
  let W := Metric.ball z (spatialFactor dw α*R)
  let E := Metric.ball z R
  let Late := Ioo (base+5*L) T
  let I (n : ℕ) := times dw R (base+2*L) (base+3*L) n
  let U (n : ℕ) := Metric.ball z (radius R n)
  have hL : 0 < L := Real.rpow_pos_of_pos (by positivity) _
  have h₂ : (H.c₁*R)^dw = 2*L := time_power dw 2 R hdw₀ (by norm_num) hR
  have h₃ : (H.c₂*R)^dw = 3*L := time_power dw 3 R hdw₀ (by norm_num) hR
  have h₅ : (H.c₃*R)^dw = 5*L := time_power dw 5 R hdw₀ (by norm_num) hR
  have h₆ : (H.c₄*R)^dw = 6*L := time_power dw 6 R hdw₀ (by norm_num) hR
  have hCalF : cal.caloric IFull W u := by
    change cal.caloric (Ioo (T-(H.c₄*R)^dw) T) W u at hCal
    rwa [h₆] at hCal
  have hBF : Bounded (window μ IFull W) u := by
    change Bounded (window μ (Ioo (T-(H.c₄*R)^dw) T) W) u at hBound
    rwa [h₆] at hBound
  have hNF : ∀ᶠ q in window μ IFull W, 0 ≤ u q := by
    change ∀ᶠ q in window μ (Ioo (T-(H.c₄*R)^dw) T) W, 0 ≤ u q at hNonneg
    rwa [h₆] at hNonneg
  let F := window μ Late E
  have hLate : Late ⊆ IFull := Ioo_subset_Ioo_left (by linarith)
  have hRad : 4*R ≤ spatialFactor dw α*R :=
    mul_le_mul_of_nonneg_right (spatial_four_le hα) hR.le
  have hEW : E ⊆ W := Metric.ball_subset_ball (by linarith)
  have hFL : F ≤ window μ IFull W := CaloricWindowBounds.mono μ hLate hEW
  let : NeBot F := CaloricWindowBounds.neBot μ (nonempty_Ioo.mpr (by dsimp [base]; linarith))
    (Metric.isOpen_ball.measure_pos μ ⟨z,Metric.mem_ball_self hR⟩).ne'
  have hbL := bounded_mono hFL hBF
  let m := F.liminf u
  have hm₀ : 0 ≤ m := le_liminf_of_le hbL.1.isCoboundedUnder_flip (hNF.filter_mono hFL)
  have hRdh : 0 < R^dh := Real.rpow_pos_of_pos hR _
  have hRinv : R^(-dh) = (R^dh)⁻¹ := Real.rpow_neg hR.le _
  let budget := m*R^dh/K₀
  have hbud : 0 ≤ budget := div_nonneg (mul_nonneg hm₀ hRdh.le) hK₀.le
  have hIB (n : ℕ) : I n ⊆ Ioo base (base+4*L) :=
    HarnackPowerTime.early_band dw R T hdw₀ hR n
  have hIF (n : ℕ) : I n ⊆ IFull :=
    (hIB n).trans (Ioo_subset_Ioo_right (by dsimp [base]; linarith))
  have hUW (n : ℕ) : U n ⊆ W := Metric.ball_subset_ball ((radius_le hR.le n).trans (by linarith))
  have hUF (n : ℕ) : window μ (I n) (U n) ≤ window μ IFull W :=
    CaloricWindowBounds.mono μ (hIF n) (hUW n)
  have hBounds (n : ℕ) := bounded_mono (hUF n) hBF
  have hNe (n : ℕ) : NeBot (window μ (I n) (U n)) := by
    apply CaloricWindowBounds.neBot μ _ (Metric.isOpen_ball.measure_pos μ
      ⟨z,Metric.mem_ball_self (radius_pos hR n)⟩).ne'
    apply nonempty_Ioo.mpr
    change base+2*L-(1-rate n)*R^dw < base+3*L+(1-rate n)*R^dw
    have h := mul_nonneg (sub_nonneg.mpr (rate_le_one n)) (Real.rpow_nonneg hR.le dw)
    linarith
  have hCap (n : ℕ) : (window μ (I n) (U n)).limsup u ≤ (window μ IFull W).limsup u := by
    let : NeBot (window μ (I n) (U n)) := hNe n
    apply limsup_le_of_le (hBounds n).2.isCoboundedUnder_flip
    exact ((bounds_ae hBF).filter_mono (hUF n)).mono (fun _ h ↦ h.2)
  have hSlice (n : ℕ) (q : ℝ) (hq : q ∈ I n) :
      IntegrableOn (fun x ↦ u (q,x)) (U (n+1)) μ ∧
        (∫ x in U (n+1), u (q,x) ∂μ) ≤ budget := by
    have hqF := hIF n hq
    have hfin : μ (U (n+1)) < ∞ :=
      (hvolU z _ (radius_pos hR (n+1))).trans_lt ENNReal.ofReal_lt_top
    have hInt : IntegrableOn (fun x ↦ u (q,x)) (U (n+1)) μ := by
      obtain ⟨v,hv,_⟩ := hCalF
      let : IsFiniteMeasure (μ.restrict (U (n+1))) := isFiniteMeasure_restrict.mpr hfin.ne
      exact (((Lp.memLp (j (v q))).restrict (U (n+1))).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)).congr
        ((hv q hqF).filter_mono (ae_mono (Measure.restrict_mono (hUW (n+1)) le_rfl)))
    refine ⟨hInt,?_⟩
    have hMean : ∀ᶠ w in F, (K₀*R^(-dh))*(∫ x in U (n+1), u (q,x) ∂μ) ≤ u w := by
      apply eventually_window.mpr
      intro t ht
      have hGap₁ : L ≤ t-q := by linarith [(hIB n hq).2,ht.1]
      have hGap₂ : t-q ≤ 6*L := by
        have hqL : T-6*L < q := hqF.1
        linarith [ht.2]
      have hqt : q < t := sub_pos.mp (hL.trans_le hGap₁)
      refine SourceBallCaloricAveraging.lower μ p P ℱ B hadapt hsmp hc
        r dw c C hdw hcv hCv hlaw hlower hupper hp hsym s hr hn hm hu j hDir hReg hLoc hAssoc
        dh cV CV hcV hvolL hvolU z (spatialFactor dw α*R) IFull u hCalF
        (eventually_window.mp hNF) q t T hqF hqt ht.2 (Ioo_subset_Ioo_left hqF.1.le)
        (U (n+1)) E measurableSet_ball measurableSet_ball (hUW (n+1)) hEW hfin (K₀*R^(-dh)) ?_
      intro x hx y hy
      exact HarnackMinorantScale.bound (SourceBallHuntDensityMeasurable.kernel p P B)
        dw dh r α A₀ hdw₀ hr hdim hα hA₀ hKernel z x y R (t-q) hR hx
        (Metric.ball_subset_ball (radius_le hR.le (n+1)) hy) hGap₁ hGap₂
    have hm := le_liminf_of_le hbL.1.isCoboundedUnder_flip hMean
    change (K₀*R^(-dh))*(∫ x in U (n+1), u (q,x) ∂μ) ≤ m at hm
    rw [hRinv] at hm
    have h₀ := (mul_le_mul_of_nonneg_right hm hRdh.le)
    have he (x : ℝ) : K₀*(R^dh)⁻¹*x*R^dh = x*K₀ := by field_simp
    rw [he] at h₀
    exact (le_div_iff₀ hK₀).mpr h₀
  have he := CaloricAverageAbsorption.bound μ dw hdw₀ cal δ θ hδ hδ₁.le hθ hStep
    k I U (fun _ ↦ measurableSet_ball) hNe u
    (fun n ↦ cal.restrict (hIF n) (hUW n) hCalF) hBounds
    (fun n ↦ hNF.filter_mono (hUF n)) ((window μ IFull W).limsup u)
    budget (V₀*R^dh) B₀ hbud (mul_pos hV₀ hRdh) hB₀ hθk₁ hprod hCap hSlice
    (time_next dw R _ _ hR)
    (fun n q hq x hx ↦ HarnackGrowingWindows.centers μ dw dh cV CV R _ _ ζ hdw₁ hR hcV
      hζ hζ₁ hvolL hvolU z n q hq x hx)
  have hn : (budget/(V₀*R^dh))/D = factor*m := by
    dsimp only [budget,factor]
    field_simp
  change (window μ (I 0) (U 0)).limsup u ≤ (budget/(V₀*R^dh))/D at he
  rw [hn] at he
  change (window μ (Ioo (T-(H.c₄*R)^dw+(H.c₁*R)^dw) (T-(H.c₄*R)^dw+(H.c₂*R)^dw)) E).limsup u ≤
    factor*(window μ (Ioo (T-(H.c₄*R)^dw+(H.c₃*R)^dw) T) E).liminf u
  rw [h₂,h₃,h₅,h₆]
  simpa only [I,U,times_zero,radius_zero] using he

end BCCK.SourceCaloricHarnack
