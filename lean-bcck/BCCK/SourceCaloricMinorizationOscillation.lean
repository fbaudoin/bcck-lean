module

public import BCCK.SourceBallCaloricAveraging
public import BCCK.SourceCylinderMinorization
public import BCCK.ParabolicHarnackCylinders

/-! # The source killed-kernel lower bound contracts caloric oscillations -/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.SourceCaloricMinorizationOscillation
open CaloricWindowBounds ParabolicHarnackCylinders SourceDirichletFormContract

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
/-- The oscillation contraction follows from the actual killed density
and the original weak caloric comparison, uniformly over every cylinder. -/
theorem contraction :
    ∃ δ θ : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < θ ∧ θ < 1 ∧
      ∀ t z R, 0 < R → ∀ u : ℝ × X → ℝ,
        OriginalWeakCaloricFamily.IsCaloric μ j (Ioo (t-R^dw) t) (Metric.ball z R) u →
        Bounded (backward μ dw t z R) u →
        osc (backward μ dw t z (δ*R)) u ≤ θ*osc (backward μ dw t z R) u := by
  let : ProperSpace X := AhlforsProper.properSpace μ dh cV CV hcV hvolL hvolU
  let : Measure.IsOpenPosMeasure μ := HeatKernelPointwise.openPos_of_lower μ dh cV hcV hvolL
  obtain ⟨ε,δ,a₀,hε,hε₁,hδ,hδ₁,hgap,ha₀,hminor⟩ :=
    SourceCylinderMinorization.bound μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp hr dh hdim
  let V₀ := cV*δ^dh
  have hV : 0 < V₀ := mul_pos hcV (Real.rpow_pos_of_pos hδ _)
  let a := min a₀ (1/(2*V₀))
  have ha : 0 < a := lt_min ha₀ (one_div_pos.mpr (mul_pos two_pos hV))
  have haV : a*(2*V₀) ≤ 1 :=
    (le_div_iff₀ (mul_pos two_pos hV)).mp (min_le_right _ _)
  let θ := 1-a*V₀
  have hθ : 0 < θ ∧ θ < 1 := by dsimp only [θ]; constructor <;> nlinarith [mul_pos ha hV]
  refine ⟨δ,θ,hδ,by linarith,hθ.1,hθ.2,?_⟩
  intro t z R hR u hCal hB
  let I := Ioo (t-R^dw) t
  let I' := Ioo (t-(δ*R)^dw) t
  let U := Metric.ball z R
  let W := Metric.ball z (R/2)
  let E := Metric.ball z (δ*R)
  let F := backward μ dw t z R
  let G := backward μ dw t z (δ*R)
  let m := F.liminf u
  let M := F.limsup u
  let s₀ := t-(ε*R)^dw
  have hdw₀ : 0 < dw := zero_lt_one.trans hdw
  have hδR : 0 < δ*R := mul_pos hδ hR
  have hεR : 0 < ε*R := mul_pos hε hR
  have hεpow : (ε*R)^dw < R^dw := Real.rpow_lt_rpow hεR.le (by nlinarith) hdw₀
  have hGap : (δ*R)^dw < (ε*R)^dw := by
    rw [Real.mul_rpow hδ.le hR.le,Real.mul_rpow hε.le hR.le]
    exact mul_lt_mul_of_pos_right (sub_pos.mp hgap) (Real.rpow_pos_of_pos hR _)
  have h₀ : s₀ ∈ I := ⟨by dsimp [s₀]; linarith,
    sub_lt_self _ (Real.rpow_pos_of_pos hεR _)⟩
  have hS : Ioo s₀ t ⊆ I := Ioo_subset_Ioo_left h₀.1.le
  have hWU : W ⊆ U := Metric.ball_subset_ball (by linarith)
  have hEW : E ⊆ W := Metric.ball_subset_ball (by nlinarith)
  have hEfin : μ E < ∞ := (hvolU z (δ*R) hδR).trans_lt ENNReal.ofReal_lt_top
  let : NeBot F := backward_neBot μ dw t z hR
  let : NeBot G := backward_neBot μ dw t z hδR
  have hBounds (q : ℝ) (hq : q ∈ I) : ∀ᵐ x ∂μ.restrict W, m ≤ u (q,x) ∧ u (q,x) ≤ M :=
    (eventually_window.mp (bounds_ae hB) q hq).filter_mono
      (ae_mono (Measure.restrict_mono hWU le_rfl))
  have hCalW := OriginalWeakCaloricFamily.restrict μ j (Subset.rfl : I ⊆ I) hWU hCal
  have hFint : IntegrableOn (fun y ↦ u (s₀,y)) E μ := by
    obtain ⟨v,hv,_⟩ := hCalW
    have : IsFiniteMeasure (μ.restrict E) := isFiniteMeasure_restrict.mpr hEfin.ne
    exact ((Lp.memLp (j (v s₀))).restrict E).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2) |>.congr
      ((hv s₀ h₀).filter_mono (ae_mono (Measure.restrict_mono hEW le_rfl)))
  have hAverage (g : ℝ × X → ℝ) (hg : OriginalWeakCaloricFamily.IsCaloric μ j I W g)
      (hg₀ : ∀ q ∈ I, ∀ᵐ x ∂μ.restrict W, 0 ≤ g (q,x)) :
      ∀ᶠ q in G, (a*R^(-dh))*(∫ y in E, g (s₀,y) ∂μ) ≤ g q := by
    apply eventually_window.mpr
    intro q hq
    have hq₀ : s₀ < q := by dsimp [s₀]; linarith [hq.1]
    refine SourceBallCaloricAveraging.lower μ p P ℱ B hadapt hsmp hc
      r dw c C hdw hcv hCv hlaw hlower hupper hp hsym s hr hn hm hu j hDir hReg hLoc hAssoc
      dh cV CV hcV hvolL hvolU z (R/2) I g hg hg₀ s₀ q t h₀ hq₀ hq.2 hS E E
      measurableSet_ball measurableSet_ball hEW hEW hEfin (a*R^(-dh)) ?_
    intro x hx y hy
    apply (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hR.le _)).trans
    apply hminor z R hR x y hx.le hy.le (q-s₀).toNNReal
    · rw [Real.coe_toNNReal _ (sub_nonneg.mpr hq₀.le)]
      dsimp [s₀]
      linarith [hq.1]
    · rw [Real.coe_toNNReal _ (sub_nonneg.mpr hq₀.le)]
      dsimp [s₀]
      linarith [hq.2]
  have hlo := hAverage (fun q ↦ u q-m) ?_ (fun q hq ↦ (hBounds q hq).mono fun _ h ↦ sub_nonneg.mpr h.1)
  swap
  · have he := OriginalWeakCaloricFamily.affine μ j hReg hDir.markov hLoc hCalW 1 (-m)
    simpa only [one_mul,sub_eq_add_neg] using he
  have hhi := hAverage (fun q ↦ M-u q) ?_ (fun q hq ↦ (hBounds q hq).mono fun _ h ↦ sub_nonneg.mpr h.2)
  swap
  · have he := OriginalWeakCaloricFamily.affine μ j hReg hDir.markov hLoc hCalW (-1) M
    simpa only [neg_one_mul,sub_eq_add_neg,add_comm] using he
  have hcontract := CaloricKernelAveraging.oscillation μ measurableSet_ball hEfin hFint
    m M (a*R^(-dh)) hlo hhi
  have hM : V₀ ≤ R^(-dh)*(μ E).toReal := by
    have hvol := ENNReal.toReal_mono hEfin.ne (hvolL z (δ*R) hδR)
    rw [ENNReal.toReal_ofReal (mul_nonneg hcV.le (Real.rpow_nonneg hδR.le _))] at hvol
    have hh := mul_le_mul_of_nonneg_left hvol (Real.rpow_nonneg hR.le (-dh))
    rw [Real.mul_rpow hδ.le hR.le] at hh
    have he : R^(-dh)*(cV*(δ^dh*R^dh)) = V₀ := by
      calc
        _ = V₀*(R^(-dh)*R^dh) := by dsimp [V₀]; ring
        _ = _ := by rw [← Real.rpow_add hR]; simp
    rwa [he] at hh
  have hθM : 1-(a*R^(-dh))*(μ E).toReal ≤ θ := by
    have h := mul_le_mul_of_nonneg_left hM ha.le
    dsimp only [θ]
    rw [mul_assoc]
    linarith
  exact hcontract.trans (mul_le_mul_of_nonneg_right hθM (osc_nonneg hB))

end BCCK.SourceCaloricMinorizationOscillation
