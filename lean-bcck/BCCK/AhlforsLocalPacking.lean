module
public import BCCK.AhlforsCoveringExponent
public import BCCK.MetricKolmogorovDyadic

/-! # Uniform local packing in the metric of the moment condition -/

@[expose] public section
open MeasureTheory Set Metric
open scoped ENNReal NNReal
noncomputable section

namespace BCCK.AhlforsLocalPacking

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (μ : Measure X) (d c C : ℝ) (hc : 0 < c) (hC : 0 < C)
  (hl : ∀ x : X, ∀ r > 0, ENNReal.ofReal (c*r^d) ≤ μ (ball x r))
  (hu : ∀ x : X, ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (C*r^d))

include hc hC hl hu in
/-- A finite separated family in a ball of comparable radius has a uniform
cardinality bound, independent of the center and the separation scale. -/
theorem local_card (x : X) (ε K : ℝ) (hε : 0 < ε) (hK : 0 ≤ K)
    (F : Finset X) (hF : (F : Set X) ⊆ closedBall x (K*ε))
    (hsep : (F : Set X).Pairwise (fun y z ↦ ε < dist y z)) :
    (F.card : ℝ) ≤ C*(K+1/2)^d/(c*(1/2:ℝ)^d) := by
  have hhalf : 0 < (1/2 : ℝ) := by norm_num
  have hK' : 0 < K+1/2 := add_pos_of_nonneg_of_pos hK hhalf
  have hd : (F : Set X).PairwiseDisjoint (fun y ↦ ball y (ε/2)) := by
    intro y hy z hz hyz
    apply ball_disjoint_ball
    have hs := (hsep hy hz hyz).le
    linarith
  have hsub : (⋃ y ∈ F, ball y (ε/2)) ⊆ ball x ((K+1/2)*ε) := by
    intro y hy
    obtain ⟨z,hz⟩ := mem_iUnion.mp hy
    obtain ⟨hzF,hzy⟩ := mem_iUnion.mp hz
    have h := (dist_triangle y z x).trans_lt (add_lt_add_of_lt_of_le hzy (hF hzF))
    change dist y x < _
    linarith
  have hsmall : 0 < c*(ε/2)^d := mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)
  have hbig : 0 < C*((K+1/2)*ε)^d :=
    mul_pos hC (Real.rpow_pos_of_pos (mul_pos hK' hε) _)
  have hsum : (F.card : ℝ≥0∞) * ENNReal.ofReal (c*(ε/2)^d) ≤
      ENNReal.ofReal (C*((K+1/2)*ε)^d) := calc
    _ = ∑ _y ∈ F, ENNReal.ofReal (c*(ε/2)^d) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ F, μ (ball y (ε/2)) := Finset.sum_le_sum (fun y _ ↦ hl y _ (by positivity))
    _ = μ (⋃ y ∈ F, ball y (ε/2)) :=
      (measure_biUnion_finset hd (fun _ _ ↦ measurableSet_ball)).symm
    _ ≤ _ := (measure_mono hsub).trans (hu x _ (mul_pos hK' hε))
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hsmall.le,
    ENNReal.toReal_ofReal hbig.le] at hreal
  have hpos : 0 < ε^d := Real.rpow_pos_of_pos hε _
  have ht : ε/2 = (1/2)*ε := by ring
  rw [ht, Real.mul_rpow hhalf.le hε.le, Real.mul_rpow hK'.le hε.le] at hreal
  apply (le_div_iff₀ (mul_pos hc (Real.rpow_pos_of_pos hhalf _))).mpr
  apply (le_of_mul_le_mul_right ?_ hpos)
  simpa only [mul_assoc] using hreal

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- Compact subsets admit finite internal, separated nets at each positive scale. -/
theorem exists_separated_net {A : Set X} {L : ℝ≥0∞} (hA : HasCoveringExponent A L d)
    (hL : L ≠ ⊤) (hd : 0 ≤ d) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ F : Finset X, (F : Set X) ⊆ A ∧ IsCover ε A (F : Set X) ∧ IsSeparated ε (F : Set X) ∧
      (F.card : ℕ∞) = packingNumber ε A := by
  classical
  have hhalf : (ε/2 : ℝ≥0) ≠ 0 := (div_pos hε (by norm_num)).ne'
  have hbound := (packingNumber_two_mul_le_externalCoveringNumber (ε/2) A).trans
    (externalCoveringNumber_le_coveringNumber (ε/2) A)
  have hmul : 2*(ε/2) = ε := by ring
  rw [hmul] at hbound
  have hfing : packingNumber ε A ≠ ⊤ :=
    ne_top_of_le_ne_top (hA.coveringNumber_ne_top hhalf hL hd) hbound
  let S := maximalSeparatedSet ε A
  have hS : S.Finite := encard_ne_top_iff.mp (by
    change (maximalSeparatedSet ε A).encard ≠ ⊤
    rw [encard_maximalSeparatedSet hfing]
    exact hfing)
  refine ⟨hS.toFinset, ?_, ?_, ?_, hS.encard_eq_coe_toFinset_card.symm.trans (encard_maximalSeparatedSet hfing)⟩
  · simpa only [hS.coe_toFinset] using maximalSeparatedSet_subset (ε := ε) (A := A)
  · simpa only [hS.coe_toFinset] using isCover_maximalSeparatedSet hfing
  · simpa only [hS.coe_toFinset] using isSeparated_maximalSeparatedSet (ε := ε) (A := A)

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- The separated dyadic nets retain the original covering exponent. -/
theorem exists_separated_dyadic_nets {A : Set X} {L : ℝ≥0∞} (hA : HasCoveringExponent A L d)
    (hL : L ≠ ⊤) (hd : 0 ≤ d) :
    ∃ F : ℕ → Finset X, (∀ n, (F n : Set X) ⊆ A) ∧
      (∀ n, IsCover ((1/2:ℝ≥0)^n) A (F n : Set X)) ∧
      (∀ n, IsSeparated ↑((1/2:ℝ≥0)^n) (F n : Set X)) ∧
      (∀ n, ((F n).card : ℝ≥0∞) ≤ ((L+1)*(2:ℝ≥0∞)^d)*((2:ℝ≥0∞)^d)^n) := by
  let ε (n : ℕ) : ℝ≥0 := (1/2)^n
  have hε (n : ℕ) : 0 < ε n := pow_pos (by norm_num) n
  have h (n : ℕ) := exists_separated_net d hA hL hd (ε n) (hε n)
  choose F hsub hcover hsep hcard using h
  obtain ⟨G,hG,hcov,hsize⟩ := MetricKolmogorovNets.exists_dyadic_nets hA hL hd
  refine ⟨F,hsub,hcover,hsep,?_⟩
  intro n
  have hcompare := (packingNumber_two_mul_le_externalCoveringNumber (ε (n+1)) A).trans
    (externalCoveringNumber_le_coveringNumber (ε (n+1)) A)
  have hhalf : 2*ε (n+1) = ε n := by dsimp only [ε]; rw [pow_succ]; ring
  rw [hhalf,← hcard n] at hcompare
  have hGN := (show IsCover (ε (n+1)) A (G (n+1) : Set X) from hcov (n+1)).coveringNumber_le_encard
    (hG (n+1))
  rw [Set.encard_coe_eq_coe_finsetCard] at hGN
  have hFG : ((F n).card : ℝ≥0∞) ≤ (G (n+1)).card := by exact_mod_cast hcompare.trans hGN
  refine hFG.trans ((hsize (n+1)).trans_eq ?_)
  rw [pow_succ]
  ring

private theorem dist_le_of_edist_le {Y : Type*} [MetricSpace Y] {x y : Y} {r : ℝ≥0}
    (h : edist x y ≤ (r : ℝ≥0∞)) : dist x y ≤ (r : ℝ) := by
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at h
  exact (ENNReal.ofReal_le_ofReal_iff (NNReal.zero_le_coe (q := r))).mp h

private theorem lt_dist_of_lt_edist {Y : Type*} [MetricSpace Y] {x y : Y} {r : ℝ≥0}
    (h : (r : ℝ≥0∞) < edist x y) : (r : ℝ) < dist x y := by
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at h
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.zero_le_coe (q := r))).mp h

include hc hC hl hu in
/-- Close pairs from two nets have a number of neighbors bounded independently of scale. -/
theorem close_card {Y : Type*} [MetricSpace Y] (e : Y → X) (he : Isometry e)
    (F G : Finset Y) (η r : ℝ≥0) (hη : 0 < η)
    (K : ℝ) (hK : 0 ≤ K) (hr : (r : ℝ) ≤ K*(η : ℝ))
    (hsep : IsSeparated η (G : Set Y)) :
    ((MetricKolmogorovDyadic.closeEdges F G r).card : ℝ) ≤
      (F.card : ℝ) * (C*(K+1/2)^d/(c*(1/2:ℝ)^d)) := by
  classical
  let neighbors (x : Y) := G.filter (fun y ↦ edist x y ≤ r)
  have hneighbor (x : Y) : ((neighbors x).card : ℝ) ≤ C*(K+1/2)^d/(c*(1/2:ℝ)^d) := by
    let S := (neighbors x).image e
    have hS : S.card = (neighbors x).card := Finset.card_image_of_injective _ he.injective
    rw [← hS]
    apply local_card μ d c C hc hC hl hu (e x) (η:ℝ) K hη hK S
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
      rw [mem_closedBall, he.dist_eq, dist_comm]
      exact (dist_le_of_edist_le (Finset.mem_filter.mp hy).2).trans hr
    · intro y hy z hz hyz
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
      rw [he.dist_eq]
      exact lt_dist_of_lt_edist
        (hsep (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 (ne_of_apply_ne e hyz))
  let B := F.biUnion (fun x ↦ (neighbors x).image (Prod.mk x))
  have hsub : MetricKolmogorovDyadic.closeEdges F G r ⊆ B := by
    intro q hq
    obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hq
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hm
    exact Finset.mem_biUnion.mpr ⟨q.1,h₁,Finset.mem_image.mpr ⟨q.2,Finset.mem_filter.mpr ⟨h₂,hd⟩,by cases q; rfl⟩⟩
  calc
    _ ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ x ∈ F, (((neighbors x).image (Prod.mk x)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le (s := F) (t := fun x ↦ (neighbors x).image (Prod.mk x))
    _ ≤ ∑ _x ∈ F, C*(K+1/2)^d/(c*(1/2:ℝ)^d) := by
      apply Finset.sum_le_sum
      intro x _
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h)]
      exact hneighbor x
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

include hc hC hl hu in
/-- Same-level and adjacent-level edges have single-net growth under the original local packing bounds. -/
theorem dyadic_edge_card {Y : Type*} [MetricSpace Y] (e : Y → X) (he : Isometry e)
    (F : ℕ → Finset Y) (hsep : ∀ n, IsSeparated (↑((1/2:ℝ≥0)^n)) (F n : Set Y)) :
    ∃ K : ℝ, 0 < K ∧ ∀ n, ((MetricKolmogorovDyadic.edges F n).card : ℝ) ≤ K*(F n).card := by
  classical
  let K : ℝ := C*(6+1/2)^d/(c*(1/2:ℝ)^d)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨2*K,by positivity,?_⟩
  intro n
  let ε : ℝ≥0 := (1/2)^n
  let ε' : ℝ≥0 := (1/2)^(n+1)
  have hε : 0 < ε := pow_pos (by norm_num) _
  have hε' : 0 < ε' := pow_pos (by norm_num) _
  have h₁ : (((3*ε : ℝ≥0) : ℝ)) ≤ 6*(ε:ℝ) := by push_cast; linarith [show (0:ℝ) ≤ (ε:ℝ) from hε.le]
  have h₂ : (((3*ε : ℝ≥0) : ℝ)) ≤ 6*(ε':ℝ) := by
    have h : (ε':ℝ) = (ε:ℝ)/2 := by dsimp [ε',ε]; rw [pow_succ]; ring
    push_cast
    rw [h]
    linarith
  have hL := close_card μ d c C hc hC hl hu e he (F n) (F n) ε (3*ε) hε 6 (by norm_num) h₁ (hsep n)
  have hR := close_card μ d c C hc hC hl hu e he (F n) (F (n+1)) ε' (3*ε) hε' 6 (by norm_num) h₂ (hsep (n+1))
  unfold MetricKolmogorovDyadic.edges
  have hsum := Finset.card_union_le (MetricKolmogorovDyadic.closeEdges (F n) (F n) (3*ε))
    (MetricKolmogorovDyadic.closeEdges (F n) (F (n+1)) (3*ε))
  have hcast : (((MetricKolmogorovDyadic.closeEdges (F n) (F n) (3*ε)) ∪
      (MetricKolmogorovDyadic.closeEdges (F n) (F (n+1)) (3*ε))).card : ℝ) ≤
      ((MetricKolmogorovDyadic.closeEdges (F n) (F n) (3*ε)).card : ℝ) +
      ((MetricKolmogorovDyadic.closeEdges (F n) (F (n+1)) (3*ε)).card : ℝ) := by exact_mod_cast hsum
  exact hcast.trans ((add_le_add hL hR).trans_eq (by dsimp only [K]; ring))

end BCCK.AhlforsLocalPacking
