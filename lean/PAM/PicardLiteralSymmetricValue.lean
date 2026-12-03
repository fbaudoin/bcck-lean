module

public import PAM.PicardLiteralSum
public import PAM.OrderedWienerSymmetric

/-!
# Literal symmetric spatial heat-chain series

The normalized simultaneous time/spatial average of the actual ordered series
is the spatial series with the manuscript's symmetric q coefficient and the
original physical delta tensors. Absolute norm convergence justifies every
spatial reindexing and finite permutation exchange.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators

noncomputable section

namespace PAM.PicardLiteralSymmetricValue

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Reindex original vertex tuples by a slot permutation. -/
def vertexPerm {n : ℕ} (p : Equiv.Perm (Fin n)) : (Fin n → V) ≃ (Fin n → V) where
  toFun y := y ∘ p
  invFun y := y ∘ p.symm
  left_inv y := by funext i; simp
  right_inv y := by funext i; simp

/-- Physical delta tensors retain the literal slot action. -/
theorem permute_deltaAtom {n : ℕ} (p : Equiv.Perm (Fin n)) (y : Fin n → V) :
    OrderedWienerTensor.permute (PicardLiteralSpatial.Spatial G N) p
      (PicardLiteralSpatial.deltaAtom G N n y) =
        PicardLiteralSpatial.deltaAtom G N n (y ∘ p) := by
  exact OrderedWienerTensor.permute_pureHilbert _ p _

/-- Inverse spatial permutation cancels the reindexed physical delta slots. -/
theorem permute_term {n : ℕ} (p : Equiv.Perm (Fin n)) (β : ℝ) (f : G.Bounded)
    (t : ℝ≥0) (x : V) (y : Fin n → V) (s : Fin n → ℝ≥0) :
    OrderedWienerTensor.permute (PicardLiteralSpatial.Spatial G N) p.symm
      (PicardLiteralSpatial.term G N β f n t x (y ∘ p) (s ∘ p)) =
        PicardLiteralKernel.orderedQ G β f n t x (y ∘ p) (s ∘ p) •
          PicardLiteralSpatial.deltaAtom G N n y := by
  rw [PicardLiteralSpatial.term_eq_q_deltaAtom, map_smul, permute_deltaAtom]
  congr 2
  funext i
  simp

/-- Each reindexed ordered series remains absolutely norm convergent after
inverse spatial permutation, without a vertex-countability hypothesis. -/
theorem summable_norm_permutedTerm (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded) (n : ℕ)
    (t : ℝ≥0) (x : V) (s : Fin n → ℝ≥0) (p : Equiv.Perm (Fin n)) :
    Summable (fun y : Fin n → V ↦
      ‖PicardLiteralKernel.orderedQ G β f n t x (y ∘ p) (s ∘ p) •
        PicardLiteralSpatial.deltaAtom G N n y‖) := by
  have hs := (vertexPerm (V := V) p).summable_iff.mpr
    (PicardLiteralSum.summable_norm_term G N β L hL hd f n t x (s ∘ p))
  change Summable (fun y : Fin n → V ↦
    ‖PicardLiteralSpatial.term G N β f n t x (y ∘ p) (s ∘ p)‖) at hs
  simpa only [← permute_term G N p β f t x,
    LinearIsometry.norm_map] using hs

/-- Reindexing the actual ordered spatial sum gives its literal inverse
spatial-permutation value. -/
theorem permute_value (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded) (n : ℕ)
    (t : ℝ≥0) (x : V) (s : Fin n → ℝ≥0) (p : Equiv.Perm (Fin n)) :
    OrderedWienerTensor.permute (PicardLiteralSpatial.Spatial G N) p.symm
      (PicardLiteralSum.value G N β f n t x (s ∘ p)) =
        ∑' y : Fin n → V,
          PicardLiteralKernel.orderedQ G β f n t x (y ∘ p) (s ∘ p) •
            PicardLiteralSpatial.deltaAtom G N n y := by
  unfold PicardLiteralSum.value
  change (OrderedWienerTensor.permute (PicardLiteralSpatial.Spatial G N)
    p.symm).toContinuousLinearMap _ = _
  rw [(OrderedWienerTensor.permute (PicardLiteralSpatial.Spatial G N)
    p.symm).toContinuousLinearMap.map_tsum
      (PicardLiteralSum.summable_norm_term G N β L hL hd f n t x (s ∘ p)).of_norm]
  rw [← (vertexPerm (V := V) p).tsum_eq]
  exact tsum_congr (fun y ↦ permute_term G N p β f t x y s)

/-- The pointwise literal symmetric manuscript kernel in physical delta coordinates. -/
def value (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V)
    (s : Fin n → ℝ≥0) :
    OrderedWienerTensor.HilbertPower (PicardLiteralSpatial.Spatial G N) n :=
  ∑' y : Fin n → V, PicardLiteralKernel.symmetricQ G β f n t x y s •
    PicardLiteralSpatial.deltaAtom G N n y

/-- The literal symmetric heat-chain series is absolutely norm convergent at
every time tuple, including order zero and equal-time diagonals. -/
theorem summable_norm_term (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded) (n : ℕ)
    (t : ℝ≥0) (x : V) (s : Fin n → ℝ≥0) :
    Summable (fun y : Fin n → V ↦
      ‖PicardLiteralKernel.symmetricQ G β f n t x y s •
        PicardLiteralSpatial.deltaAtom G N n y‖) := by
  classical
  let a := (Nat.factorial n : ℝ)⁻¹
  let u := fun (p : Equiv.Perm (Fin n)) (y : Fin n → V) ↦
    PicardLiteralKernel.orderedQ G β f n t x (y ∘ p) (s ∘ p) •
      PicardLiteralSpatial.deltaAtom G N n y
  have hu (p : Equiv.Perm (Fin n)) : Summable (fun y ↦ ‖u p y‖) :=
    summable_norm_permutedTerm G N β L hL hd f n t x s p
  apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (f := fun y ↦ ‖a‖ * ∑ p : Equiv.Perm (Fin n), ‖u p y‖)
  · intro y
    change ‖(a * ∑ p : Equiv.Perm (Fin n), _) • _‖ ≤ _
    rw [mul_smul, Finset.sum_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
  · exact (summable_sum (fun p _ ↦ hu p)).mul_left _

/-- The original normalized simultaneous time/spatial average is exactly the
literal symmetric-q spatial series. All finite/spatial exchanges are justified
by the proved absolute norm convergence. -/
theorem average_value (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded) (n : ℕ)
    (t : ℝ≥0) (x : V) (s : Fin n → ℝ≥0) :
    (Nat.factorial n : ℝ)⁻¹ •
      ∑ p : Equiv.Perm (Fin n),
        OrderedWienerTensor.permute (PicardLiteralSpatial.Spatial G N) p
          (PicardLiteralSum.value G N β f n t x (s ∘ p.symm)) =
      value G N β f n t x s := by
  classical
  have hi := Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))
    (fun p : Equiv.Perm (Fin n) ↦
      OrderedWienerTensor.permute (PicardLiteralSpatial.Spatial G N) p
        (PicardLiteralSum.value G N β f n t x (s ∘ p.symm)))
  rw [← hi]
  change (Nat.factorial n : ℝ)⁻¹ •
    ∑ p : Equiv.Perm (Fin n), OrderedWienerTensor.permute
      (PicardLiteralSpatial.Spatial G N) p.symm
      (PicardLiteralSum.value G N β f n t x (s ∘ p)) = _
  simp_rw [permute_value G N β L hL hd f n t x s]
  rw [← Summable.tsum_finsetSum (fun p _ ↦
    (summable_norm_permutedTerm G N β L hL hd f n t x s p).of_norm)]
  rw [← tsum_const_smul'']
  unfold value
  apply tsum_congr
  intro y
  rw [← Finset.sum_smul, ← mul_smul]
  rfl

/-- On every actually sorted time tuple the explicit symmetric spatial series
is the manuscript heat-chain product with exactly its original inverse factorial. -/
theorem value_of_sorted (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0)
    (x : V) (s : Fin n → ℝ≥0) (p : Equiv.Perm (Fin n))
    (hp : (s ∘ p) ∈ PicardLiteralKernel.simplex n t) :
    value G N β f n t x s = (Nat.factorial n : ℝ)⁻¹ •
      ∑' y : Fin n → V, PicardLiteralKernel.qAmplitude G β f n (s ∘ p) (y ∘ p) t x •
        PicardLiteralSpatial.deltaAtom G N n y := by
  unfold value
  simp_rw [PicardLiteralKernel.symmetricQ_of_sorted G β f n t x _ s p hp, mul_smul]
  exact tsum_const_smul'' _

/-- The explicitly defined literal symmetric series has zero value on each
equal-time diagonal, independently of any choice of an L² representative. -/
theorem value_eq_zero_of_not_injective (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0)
    (x : V) (s : Fin n → ℝ≥0) (hs : ¬ Function.Injective s) :
    value G N β f n t x s = 0 := by
  unfold value
  simp only [PicardLiteralKernel.symmetricQ_eq_zero_of_not_injective G β f n t x _ s hs,
    zero_smul, tsum_zero]

end PAM.PicardLiteralSymmetricValue
