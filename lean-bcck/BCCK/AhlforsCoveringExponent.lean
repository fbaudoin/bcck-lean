module
public import BCCK.AhlforsProper
public import Mathlib.Topology.MetricSpace.CoveringExponent

/-! # Exact dimensional covering bound from the original two Ahlfors inequalities -/
@[expose] public section
open MeasureTheory Set Metric
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.AhlforsCoveringExponent

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (μ : Measure X) (dh c C : ℝ) (hc : 0 < c)
  (hlower : ∀ x : X, ∀ r : ℝ, 0 < r → ENNReal.ofReal (c*r^dh) ≤ μ (ball x r))
  (hupper : ∀ x : X, ∀ r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (C*r^dh))

include hc hlower hupper in
/-- Disjoint balls give the genuine inverse-power cardinal bound on any finite separated family. -/
theorem cardinal_le (o : X) (R : ℝ) (hR : 0 ≤ R) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (F : Finset X) (hF : (F : Set X) ⊆ closedBall o R)
    (hsep : (F : Set X).Pairwise (fun x y ↦ ε < dist x y)) :
    (F.card : ℝ) ≤ (C*(R+1)^dh*2^dh/c)*ε^(-dh) := by
  have hd : (F : Set X).PairwiseDisjoint (fun x ↦ ball x (ε/2)) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    exact (show ε/2+ε/2 ≤ ε from by linarith).trans (hsep hx hy hxy).le
  have hsub : (⋃ x ∈ F, ball x (ε/2)) ⊆ ball o (R+1) := by
    intro x hx
    obtain ⟨z,hz⟩ := mem_iUnion.mp hx
    obtain ⟨hzF,hzx⟩ := mem_iUnion.mp hz
    have ha := (dist_triangle x z o).trans_lt (add_lt_add_of_lt_of_le hzx (hF hzF))
    change dist x o < R+1
    linarith
  have hsmall : 0 < c*(ε/2)^dh := mul_pos hc (Real.rpow_pos_of_pos (by linarith) _)
  have hsum : (F.card : ℝ≥0∞) * ENNReal.ofReal (c*(ε/2)^dh) ≤
      ENNReal.ofReal (C*(R+1)^dh) := calc
    _ = ∑ _x ∈ F, ENNReal.ofReal (c*(ε/2)^dh) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ F, μ (ball x (ε/2)) := Finset.sum_le_sum (fun x _ ↦ hlower x _ (by linarith))
    _ = μ (⋃ x ∈ F, ball x (ε/2)) :=
      (measure_biUnion_finset hd (fun _ _ ↦ isOpen_ball.measurableSet)).symm
    _ ≤ _ := (measure_mono hsub).trans (hupper o _ (by linarith))
  have hC : 0 ≤ C := by
    have ha := (hlower o 1 one_pos).trans (hupper o 1 one_pos)
    simp only [Real.one_rpow,mul_one] at ha
    have hn := (ENNReal.ofReal_pos.mpr hc).trans_le ha
    exact (ENNReal.ofReal_pos.mp hn).le
  have hhigh : 0 ≤ C*(R+1)^dh := mul_nonneg hC (Real.rpow_nonneg (by linarith) _)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal hsmall.le,
    ENNReal.toReal_ofReal hhigh] at hreal
  calc
    _ ≤ C*(R+1)^dh/(c*(ε/2)^dh) := (le_div_iff₀ hsmall).mpr hreal
    _ = _ := by
      rw [Real.div_rpow hε.le (by norm_num : (0 : ℝ) ≤ 2),Real.rpow_neg hε.le]
      have hεp : ε^dh ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
      have h2p : (2 : ℝ)^dh ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
      field_simp

include hc hlower hupper in
/-- Every small radius has a genuine internal cover of the expected exact dimensional order. -/
theorem exists_net (o : X) (R : ℝ) (hR : 0 ≤ R) (ε : ℝ≥0)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ F : Finset X, (F : Set X) ⊆ closedBall o R ∧
      IsCover ε (closedBall o R) (F : Set X) ∧
      (F.card : ℝ) ≤ (C*(R+1)^dh*2^dh/c)*(ε:ℝ)^(-dh) := by
  classical
  have hεr : (0 : ℝ) < (ε : ℝ) := hε
  obtain ⟨S,hS⟩ := zorn_subset
    {s : Set X | s ⊆ closedBall o R ∧ s.Pairwise (fun x y ↦ (ε:ℝ) < dist x y)}
    (fun a ha hchain ↦ by
      refine ⟨⋃₀ a,⟨?_,?_⟩,fun t ht ↦ subset_sUnion_of_mem ht⟩
      · intro x hx
        obtain ⟨t,ht,hxt⟩ := mem_sUnion.mp hx
        exact (ha ht).1 hxt
      · intro x hx y hy hxy
        obtain ⟨a₁,ha₁,hxa⟩ := mem_sUnion.mp hx
        obtain ⟨a₂,ha₂,hya⟩ := mem_sUnion.mp hy
        rcases hchain.total ha₁ ha₂ with h | h
        · exact (ha ha₂).2 (h hxa) hya hxy
        · exact (ha ha₁).2 hxa (h hya) hxy)
  have hf := AhlforsProper.finite_separated μ dh c C hc hlower hupper o R hR
    ε hεr S hS.1.1 hS.1.2
  have hcover : IsCover ε (closedBall o R) S := by
    intro x hx
    by_contra! hnone
    have hsep : (insert x S).Pairwise (fun y z ↦ (ε:ℝ) < dist y z) := by
      apply hS.1.2.insert
      intro y hy hxy
      have he : (ε:ℝ) < dist x y := by
        have h := hnone y hy
        change ¬ edist x y ≤ (ε : ℝ≥0∞) at h
        have hlt := lt_of_not_ge h
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hlt
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.zero_le_coe)).mp hlt
      exact ⟨he,by rwa [dist_comm]⟩
    have hsub : insert x S ⊆ closedBall o R := insert_subset hx hS.1.1
    have hxs : x ∈ S := hS.2 ⟨hsub,hsep⟩ (subset_insert x S) (mem_insert x S)
    apply hnone x hxs
    change edist x x ≤ (ε : ℝ≥0∞)
    simp
  refine ⟨hf.toFinset,?_,?_,?_⟩
  · simpa only [hf.coe_toFinset] using hS.1.1
  · simpa only [hf.coe_toFinset] using hcover
  · apply cardinal_le μ dh c C hc hlower hupper o R hR ε hεr hε1 hf.toFinset
    · simpa only [hf.coe_toFinset] using hS.1.1
    · simpa only [hf.coe_toFinset] using hS.1.2

end BCCK.AhlforsCoveringExponent
