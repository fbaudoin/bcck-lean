module

public import BCCK.SourceBallHuntLower

/-! # Exact squared-core original one-step survival and return

The structural core ratio and positive return probability are chosen before
all centers, radii and original starting points. The lower bound applies to
the actual original killed path law, so survival and return occur together.
The core is EXACTLY a²R at time (aR)^dw, as in source eq:one-step.
No canonical killed-kernel or iterated survival assertion is supplied.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.SourceBallSquaredCoreReturn
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [mΩ : MeasurableSpace Ω]
  (μ : Measure X) (p : ℝ → X → X → ℝ) (P : X → Measure Ω)
  [∀ x, IsProbabilityMeasure (P x)] (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X)
  (hadapt : Adapted ℱ B) (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (hc : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun s : ℝ≥0 ↦ B s ω))
  (r dw c C : ℝ) (hdw : 1 < dw) (hcv : 0 < c) (hCv : 0 < C)
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (hlower : ∀ s > 0, ∀ x y,
    c * s ^ (-r) * Real.exp (-(C * (dist x y ^ dw / s) ^ (1 / (dw - 1)))) ≤ p s x y)
  (hupper : ∀ s > 0, ∀ x y,
    p s x y ≤ C * s ^ (-r) * Real.exp (-(c * (dist x y ^ dw / s) ^ (1 / (dw - 1)))))


  [SecondCountableTopology X] [SFinite μ]
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ s > 0, ∀ x y, 0 ≤ p s x y)
  (dh cV : ℝ) (hcV : 0 < cV) (hr : 0 ≤ r) (hdim : dw * r = dh)
  (hvol : ∀ z : X, ∀ s > 0, ENNReal.ofReal (cV * s ^ dh) ≤ μ (Metric.ball z s))

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hn hcV hr hdim hvol in
/-- One structural core and positive probability work for every original ball and core start. -/
theorem lower_bound :
    ∃ a b : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ 0 < b ∧ b < 1 ∧
      ∀ (z : X) (R : ℝ), 0 < R → ∀ x, dist x z < a ^ 2 * R →
        ENNReal.ofReal b ≤ BallKilledLaw.law (P x) B z R
          (Real.toNNReal ((a * R) ^ dw))
          (Metric.ball z (a ^ 2 * R)) := by
  obtain ⟨θ, hθ, hθ1, hbound⟩ := SourceBallHuntLower.measure_lower_bound
    μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp hn hr
  let a := θ ^ (1 / dw) / 2
  have hdw0 : 0 < dw := zero_lt_one.trans hdw
  have ha : 0 < a := half_pos (Real.rpow_pos_of_pos hθ _)
  have ha1 : a ≤ 1 / 2 := by
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_one hθ.le hθ1 (one_div_nonneg.mpr hdw0.le)) (by norm_num)
  let b := ((c / 2) * Real.exp (-C)) * cV * a ^ dh
  have hb : 0 < b := mul_pos
    (mul_pos (mul_pos (half_pos hcv) (Real.exp_pos _)) hcV) (Real.rpow_pos_of_pos ha _)
  refine ⟨a, min (1 / 2) b, ha, ha1, lt_min (by norm_num) hb,
    (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro z R hR x hx
  let t : ℝ≥0 := ⟨(a * R) ^ dw, (Real.rpow_pos_of_pos (mul_pos ha hR) _).le⟩
  have hteq : Real.toNNReal ((a * R) ^ dw) = t := by
    exact Real.toNNReal_of_nonneg (Real.rpow_pos_of_pos (mul_pos ha hR) dw).le
  rw [hteq]
  have ht : 0 < t := Real.rpow_pos_of_pos (mul_pos ha hR) _
  have hcore : 0 < a ^ 2 * R := mul_pos (sq_pos_of_pos ha) hR
  have hcore_le : a ^ 2 * R ≤ a * R / 2 := by nlinarith
  have hxR : dist x z < R := by nlinarith
  have hinc : Metric.ball z (a ^ 2 * R) ⊆ Metric.ball z R := by
    intro v hv
    have hv' : dist v z < a ^ 2 * R := hv
    change dist v z < R
    nlinarith
  have hgap : ∀ v ∈ Metric.ball z (a ^ 2 * R), R / 2 ≤ R - dist v z := by
    intro v hv
    have hv' : dist v z < a ^ 2 * R := hv
    nlinarith
  have htime : (t : ℝ) ≤ θ * (R / 2) ^ dw := by
    change (a * R) ^ dw ≤ _
    have he : a * R = θ ^ (1 / dw) * (R / 2) := by dsimp [a]; ring
    rw [he, Real.mul_rpow (Real.rpow_pos_of_pos hθ _).le (half_pos hR).le]
    have hi : (θ ^ (1 / dw)) ^ dw = θ := by
      rw [one_div, Real.rpow_inv_rpow hθ.le hdw0.ne']
    rw [hi]
  have hnear : ∀ v ∈ Metric.ball z (a ^ 2 * R), dist x v ^ dw ≤ (t : ℝ) := by
    intro v hv
    have hv' : dist v z < a ^ 2 * R := hv
    have htri := dist_triangle x z v
    have hdist : dist x v ≤ a * R := by rw [dist_comm z v] at htri; linarith
    exact Real.rpow_le_rpow dist_nonneg hdist hdw0.le
  have hl := hbound x z R t ht (R / 2) (half_pos hR) (Metric.ball z (a ^ 2 * R))
    Metric.isOpen_ball.measurableSet hxR hinc hgap htime hnear
  have hcancel : (t : ℝ) ^ (-r) * (a ^ 2 * R) ^ dh = a ^ dh := by
    change ((a * R) ^ dw) ^ (-r) * (a ^ 2 * R) ^ dh = _
    rw [← Real.rpow_mul (mul_pos ha hR).le]
    have he : dw * (-r) = -dh := by nlinarith [hdim]
    have hfactor : a ^ 2 * R = a * (a * R) := by ring
    rw [he, hfactor, Real.mul_rpow ha.le (mul_pos ha hR).le,
      Real.rpow_neg (mul_pos ha hR).le]
    field_simp [(Real.rpow_pos_of_pos (mul_pos ha hR) dh).ne']
  calc
    ENNReal.ofReal (min (1 / 2) b) ≤ ENNReal.ofReal b :=
      ENNReal.ofReal_le_ofReal (min_le_right _ _)
    _ = ENNReal.ofReal
        (((c / 2) * Real.exp (-C) * (t : ℝ) ^ (-r)) * (cV * (a ^ 2 * R) ^ dh)) := by
      congr 1
      calc
        _ = ((c / 2) * Real.exp (-C)) * cV *
            ((t : ℝ) ^ (-r) * (a ^ 2 * R) ^ dh) := by rw [hcancel]
        _ = _ := by ring
    _ = ENNReal.ofReal ((c / 2) * Real.exp (-C) * (t : ℝ) ^ (-r)) *
        ENNReal.ofReal (cV * (a ^ 2 * R) ^ dh) := by rw [ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal ((c / 2) * Real.exp (-C) * (t : ℝ) ^ (-r)) *
        μ (Metric.ball z (a ^ 2 * R)) := mul_le_mul' le_rfl (hvol z _ hcore)
    _ ≤ _ := hl

end BCCK.SourceBallSquaredCoreReturn
