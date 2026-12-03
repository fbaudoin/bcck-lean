module

public import PAM.OrderedWienerFullOrthogonality

/-!
# Compatibility of the full Wiener family with the original noise

The full symmetric-power integral agrees with original chronological increment
products. At order one, the canonical symmetric tensor of every deterministic
kernel integrates to the existing first Wiener integral. These identities use
proved rectangle and coordinate density, including covariance-null directions.
-/

@[expose] public section

open MeasureTheory UniformSpace
open scoped NNReal BigOperators Topology

noncomputable section

namespace PAM.OrderedWienerCompatibility

universe u

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A literal symmetric pure tensor in the standard closed symmetric power. -/
def symmetricPure {n : ℕ} (h : Fin n → H) : OrderedWienerTensor.SymmetricPower H n :=
  ⟨OrderedWienerTensor.sym H h, OrderedWienerTensor.sym_mem H h⟩

/-- The canonical continuous linear inclusion as a one-slot symmetric tensor. -/
def firstTensor : H →L[ℝ] OrderedWienerTensor.SymmetricPower H 1 :=
  ((ContinuousMultilinearMap.ofSubsingleton ℝ H _ (0 : Fin 1)).symm
    (OrderedWienerDensityTransfer.symMultilinear H 1)).codRestrict _
      (fun h ↦ by
        simpa only [ContinuousMultilinearMap.ofSubsingleton_symm_apply_apply,
          OrderedWienerDensityTransfer.symMultilinear_apply] using
            OrderedWienerTensor.sym_mem H (fun _ : Fin 1 ↦ h))

/-- The one-slot inclusion is the literal singleton symmetrization. -/
theorem firstTensor_apply (h : H) : firstTensor H h = symmetricPure H (fun _ : Fin 1 ↦ h) := by
  apply Subtype.ext
  exact OrderedWienerDensityTransfer.symMultilinear_apply H 1 (fun _ ↦ h)

/-- The canonical one-slot inclusion preserves the original Hilbert pairing. -/
theorem inner_firstTensor (h k : H) :
    inner ℝ (firstTensor H h) (firstTensor H k) = inner ℝ h k := by
  have hi := OrderedWienerTensor.factorial_mul_inner_sym H
    (fun _ : Fin 1 ↦ h) (fun _ : Fin 1 ↦ k)
    (fun i j hij ↦ False.elim (hij (Subsingleton.elim _ _)))
  rw [firstTensor_apply, firstTensor_apply]
  change inner ℝ (OrderedWienerTensor.sym H (fun _ : Fin 1 ↦ h))
    (OrderedWienerTensor.sym H (fun _ : Fin 1 ↦ k)) = _
  simpa only [Nat.factorial_one, Nat.cast_one, one_mul, Fin.prod_univ_one] using hi

/-- First-order identification changes no deterministic Hilbert norm. -/
theorem norm_firstTensor (h : H) : ‖firstTensor H h‖ = ‖h‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [real_inner_self_eq_norm_sq] using inner_firstTensor H h h

section Noise

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Full multiple integration of a chronological rectangle gives its original
increment-product L² class, with the literal `1/n!` symmetric tensor. -/
theorem integral_rectangle (n : ℕ) (hn : 0 < n)
    (r : OrderedWienerCompletion.Rectangle V) :
    OrderedWienerFull.integral G N n
      ⟨OrderedWienerIntegral.rectangle G N n r, OrderedWienerTensor.sym_mem _ _⟩ =
        OrderedWienerCompletion.rectangleIntegral N n r := by
  let c := Finsupp.single r (1 : ℝ)
  let k : OrderedWienerCompletion.Domain G N n :=
    (SeparationQuotient.mk c : OrderedWienerCompletion.NullQuotient G N n)
  have hk : OrderedWienerIntegral.symmetricTensor G N n k =
      ⟨OrderedWienerIntegral.rectangle G N n r, OrderedWienerTensor.sym_mem _ _⟩ := by
    apply Subtype.ext
    change OrderedWienerIntegral.tensor G N n k = _
    erw [OrderedWienerIntegral.tensor_mk]
    simp only [c, OrderedWienerIntegral.rawSym, Finsupp.linearCombination_single, one_smul]
  rw [← hk, OrderedWienerFull.integral_symmetricTensor G N n hn]
  erw [OrderedWienerCompletion.integral_mk]
  simp only [c, OrderedWienerCompletion.rawIntegral, Finsupp.linearCombination_single, one_smul]

/-- The rectangle identity holds for the actual scalar representatives almost everywhere. -/
theorem integral_rectangle_ae_eq (n : ℕ) (hn : 0 < n)
    (r : OrderedWienerCompletion.Rectangle V) :
    OrderedWienerFull.integral G N n
      ⟨OrderedWienerIntegral.rectangle G N n r, OrderedWienerTensor.sym_mem _ _⟩ =ᵐ[μ]
        OrderedWienerRectangles.word N r.left r.right r.site n := by
  rw [integral_rectangle G N n hn]
  exact OrderedWienerLinear.wordLp_ae_eq N r.left r.right r.ordered r.separated n r.site

/-- One-slot coordinate kernels integrate to the original physical noise increment. -/
theorem integral_firstTensor_cutoff (a b : ℝ≥0) (hab : a ≤ b) (y : V) :
    OrderedWienerFull.integral G N 1
      (firstTensor (OrderedWienerFirst.Domain G N) (OrderedWienerFirst.cutoff G N a b y)) =
        CoordinateNoiseIntegral.noiseLp N b y - CoordinateNoiseIntegral.noiseLp N a y := by
  let r := OrderedWienerSorting.finiteRectangle (by norm_num : 0 < 1)
    (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) (fun _ : Fin 1 ↦ y) b
    (fun _ ↦ hab) (fun _ ↦ le_rfl) (fun i j hij ↦ False.elim (by
      have he : i = j := Subsingleton.elim _ _
      exact (ne_of_lt hij) he))
  have hr : (⟨OrderedWienerIntegral.rectangle G N 1 r,
      OrderedWienerTensor.sym_mem _ _⟩ :
        OrderedWienerTensor.SymmetricPower (OrderedWienerFirst.Domain G N) 1) =
      firstTensor (OrderedWienerFirst.Domain G N) (OrderedWienerFirst.cutoff G N a b y) := by
    rw [firstTensor_apply]
    apply Subtype.ext
    exact OrderedWienerSorting.rectangle_finiteRectangle G N _ _ _ _ _ _ _ _
  rw [← hr, integral_rectangle G N 1 (by norm_num)]
  apply Lp.ext
  filter_upwards [OrderedWienerLinear.wordLp_ae_eq N r.left r.right r.ordered r.separated 1 r.site,
    Lp.coeFn_sub (CoordinateNoiseIntegral.noiseLp N b y) (CoordinateNoiseIntegral.noiseLp N a y),
    CoordinateNoiseIntegral.noiseLp_ae_eq N b y,
    CoordinateNoiseIntegral.noiseLp_ae_eq N a y] with ω hw hs hb ha
  change OrderedWienerLinear.wordLp N r.left r.right r.ordered r.separated 1 r.site ω = _
  rw [hw, hs, Pi.sub_apply, hb, ha]
  simp [OrderedWienerRectangles.word, r, OrderedWienerSorting.finiteRectangle]

/-- On every deterministic kernel, the full order-one construction is exactly
the earlier first Wiener integral; agreement is proved by coordinate density. -/
theorem integral_firstTensor (h : OrderedWienerFirst.Domain G N) :
    OrderedWienerFull.integral G N 1 (firstTensor (OrderedWienerFirst.Domain G N) h) =
      OrderedWienerFirst.integral G N h := by
  let f := (OrderedWienerFull.integral G N 1).comp (firstTensor (OrderedWienerFirst.Domain G N))
  let g := (OrderedWienerFirst.integral G N).toContinuousLinearMap
  let S := LinearMap.ker (f - g).toLinearMap
  have hS : IsClosed (S : Set (OrderedWienerFirst.Domain G N)) :=
    (f - g).isClosed_ker
  have hc (a b : ℝ≥0) (y : V) : OrderedWienerFirst.cutoff G N a b y ∈ S := by
    change f _ - g _ = 0
    apply sub_eq_zero.mpr
    by_cases hab : a ≤ b
    · exact (integral_firstTensor_cutoff G N a b hab y).trans
        (OrderedWienerFirst.integral_cutoff G N a b hab y).symm
    · rw [OrderedWienerChronologicalDensity.cutoff_eq_zero_of_le G N a b (le_of_not_ge hab)]
      rw [map_zero, map_zero]
  have hh := OrderedWienerDensity.mem_of_cutoffs G N S hS hc h
  exact sub_eq_zero.mp hh

omit [μ.IsComplete] in
/-- Original chronological increment products determine a continuous multiple
integral uniquely on every positive-order standard symmetric power. -/
theorem ext_rectangle {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) (hn : 0 < n)
    (f g : OrderedWienerTensor.SymmetricPower (OrderedWienerFirst.Domain G N) n →L[ℝ] F)
    (he : ∀ r : OrderedWienerCompletion.Rectangle V,
      f ⟨OrderedWienerIntegral.rectangle G N n r, OrderedWienerTensor.sym_mem _ _⟩ =
        g ⟨OrderedWienerIntegral.rectangle G N n r, OrderedWienerTensor.sym_mem _ _⟩) :
    f = g := by
  let Q := (OrderedWienerTensor.average (OrderedWienerFirst.Domain G N) n).codRestrict _
    (fun h ↦ OrderedWienerTensor.average_mem _ h)
  have hQ (h : OrderedWienerTensor.SymmetricPower (OrderedWienerFirst.Domain G N) n) :
      Q h.val = h := Subtype.ext (OrderedWienerTensor.average_eq_self _ h)
  let d := (f - g).comp Q
  have hc (r : OrderedWienerCompletion.Rectangle V) :
      OrderedWienerIntegral.rectangle G N n r ∈ LinearMap.ker d.toLinearMap := by
    change f (Q _) - g (Q _) = 0
    have hr := hQ ⟨OrderedWienerIntegral.rectangle G N n r,
      OrderedWienerTensor.sym_mem _ _⟩
    change Q (OrderedWienerIntegral.rectangle G N n r) = _ at hr
    rw [hr]
    exact sub_eq_zero.mpr (he r)
  ext h
  have hh := OrderedWienerChronologicalDensity.mem_symmetric_of_rectangles G N hn
    (LinearMap.ker d.toLinearMap) d.isClosed_ker hc h
  change f (Q h.val) - g (Q h.val) = 0 at hh
  rw [hQ] at hh
  exact sub_eq_zero.mp hh

end Noise

end PAM.OrderedWienerCompatibility
