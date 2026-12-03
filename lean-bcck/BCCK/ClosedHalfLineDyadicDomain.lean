module

public import BCCK.EvenScalarPrimitive
public import BCCK.GaussianDerivativeEnergyLower
public import BCCK.ClosedHalfLineEvenEnergy

/-! # Continuous functions of bounded graph energy enter the actual reflecting form -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ClosedHalfLineDyadicCompatibility

open NestedIntervalReflectedLaw NestedIntervalReflectedDensity NestedIntervalDyadicEnergy
open ClosedHalfLineClosedForm ClosedHalfLineEvenExtension ClosedHalfLineEvenEnergy
open ClosedHalfLineHeatKernel

local notation "μ" => ClosedHalfLineLebesgue.measure
local notation "ν" => (volume : Measure Line)
local notation "j" => ClosedHalfLineClosedForm.inclusion
local notation "q" => imageKernel
local notation "s" => semigroup
local notation "Q" => semigroup.operator
local notation "C" => ClosedHalfLineHeatKernel.upperConstant
local notation "hc" => continuousOn_kernel
local notation "hn" => properties.nonneg
local notation "hm" => properties.mass
local notation "hs" => (fun t (_ : 0 < t) x y ↦ properties.symmetric t x y)
local notation "con" => OriginalHeatContraction.norm_apply_le μ q hc hn hm hs (1/2) C upper s
local notation "sym" => OriginalHeatContraction.inner_operator μ q hc hn hm hs (1/2) C upper s

private theorem coord_apply (x : Line) : GaussianPrimitiveEnergyBound.coord x = x 0 := by
  change axisIso.symm x = x 0
  apply axisIso.injective
  rw [axisIso.apply_symm_apply, axisIso_apply, axis_eta]

private theorem vertex_nonneg (R : ℝ) (hR : 0 ≤ R) (n k : ℕ) :
    0 ≤ vertex R n k := by dsimp [vertex, step]; positivity

/-- Any pointwise continuous \(L^2\) representative on the positive blowup
with bounded dyadic graph energies belongs to the actual reflecting form.
Its original energy equals the exact global graph limit. -/
theorem exists_form_energy_of_bdd_graphEnergy (v : HalfL2) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 0)) (hv : (v : HalfLine → ℝ) =ᵐ[μ] fun x ↦ f x)
    (B : ℝ) (hB : ∀ m n : ℕ, graphEnergy ((2:ℝ)^m) f n ≤ B) :
    ∃ u : SpaceOfForm, j u = v ∧ energy u u = ∫ r in Ioi (0:ℝ), (deriv f r)^2 := by
  let c : ℝ := (Real.sqrt 2)⁻¹
  let F : ℝ → ℝ := fun x ↦ c * f |x|
  have hFac (r : ℝ) (hr : 0 ≤ r) : F r = c*f r := by dsimp only [F]; rw [abs_of_nonneg hr]
  have hF : ContinuousOn F (Ici 0) :=
    (continuousOn_const.mul hf).congr hFac
  have hEven (x : ℝ) : F (-x) = F x := by simp only [F, abs_neg]
  have hGraph (m n : ℕ) : graphEnergy ((2:ℝ)^m) F n = c^2 * graphEnergy ((2:ℝ)^m) f n := by
    rw [graphEnergy, graphEnergy, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hFac _ (vertex_nonneg _ (by positivity) _ _), hFac _ (vertex_nonneg _ (by positivity) _ _)]
    ring
  have hB' (m n : ℕ) : graphEnergy ((2:ℝ)^m) F n ≤ c^2 * B := by
    rw [hGraph]
    exact mul_le_mul_of_nonneg_left (hB m n) (sq_nonneg _)
  obtain ⟨hLp, hP, _, _⟩ := blowup_deriv_memLp F hF (c^2 * B) hB'
  obtain ⟨hD, hPrim, hFull⟩ := EvenScalarPrimitive.extend_deriv hEven hLp hP
  have hrep : (isometry v : Line → ℝ) =ᵐ[ν] F ∘ GaussianPrimitiveEnergyBound.coord := by
    filter_upwards [coe_isometry v, quasi_fold.ae_eq_comp hv] with x hx hfx
    change isometry v x = F (GaussianPrimitiveEnergyBound.coord x)
    change v (fold x) = f |x 0| at hfx
    rw [hx, hfx, coord_apply]
  have hd (x : ℝ) (hx : x ∈ Ioi 0) : deriv F x = c * deriv f x := by
    have he : F =ᶠ[𝓝 x] fun r ↦ c * f r := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with r hr
      exact hFac r (le_of_lt hr)
    rw [he.deriv_eq]
    exact deriv_const_mul_field c
  have hScale : c^2 = 1/2 := by
    change ((Real.sqrt 2)⁻¹)^2 = _
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hE : (∫ r, (deriv F r)^2) = ∫ r in Ioi (0:ℝ), (deriv f r)^2 := by
    rw [hFull]
    have hloc : (∫ r in Ioi (0:ℝ), (deriv F r)^2) =
        c^2 * ∫ r in Ioi (0:ℝ), (deriv f r)^2 := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      change ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi 0),
        (deriv F r)^2 = c^2*(deriv f r)^2
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall fun r hr ↦ by rw [hd r hr, mul_pow]
    rw [hloc, hScale]
    ring
  have hBound (t : ℝ) (ht : 0 < t) :
      SemigroupEnergyEstimates.finiteEnergy Q t v ≤ ∫ r in Ioi (0:ℝ), (deriv f r)^2 := by
    rw [finiteEnergy_eq, ← hE]
    exact GaussianPrimitiveEnergyBound.finiteEnergy_le (isometry v) hrep
      (measurable_deriv F) hD hPrim t ht
  have hex : ∃ u : SpaceOfForm, j u = v ∧ energy u u ≤ ∫ r in Ioi (0:ℝ), (deriv f r)^2 :=
    SemigroupClosedEnergy.exists_of_finiteEnergy_bound Q semigroup.continuous con sym
      semigroup.comp semigroup.zero v _ (integral_nonneg fun _ ↦ sq_nonneg _) hBound
  obtain ⟨u, hu, hUpper⟩ := hex
  have hFL : Continuous F := by
    have htr : Continuous (fun r : ℝ ↦ (⟨|r|, abs_nonneg r⟩ : Set.Ici (0:ℝ))) :=
      continuous_abs.subtype_mk _
    exact continuous_const.mul ((continuousOn_iff_continuous_domRestrict.mp hf).comp htr)
  have hDeriv : ∀ᵐ r ∂(volume : Measure ℝ), HasDerivAt F (deriv F r) r := by
    have hprim : F = fun x ↦ F 0 + ∫ r in 0..x, deriv F r := by
      funext r
      linarith [hPrim 0 r]
    have hi : LocallyIntegrable (deriv F) volume := hD.locallyIntegrable (by norm_num)
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hi] with r hr
    exact ((hr 0).const_add (F 0)).congr_of_eventuallyEq
      (Eventually.of_forall (congrFun hprim))
  have hRepLower : (EuclideanGaussianClosedForm.inclusion 1 (extendEnergy u) : Line → ℝ)
      =ᵐ[ν] F ∘ GaussianPrimitiveEnergyBound.coord := by
    rw [inclusion_extend, hu]
    exact hrep
  have hLower := GaussianPrimitiveEnergyBound.derivative_energy_le (extendEnergy u) hRepLower
    hFL.measurable hD hDeriv
  rw [energy_self, hE] at hLower
  exact ⟨u, hu, le_antisymm hUpper hLower⟩

theorem exists_form_of_bdd_graphEnergy (v : HalfL2) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 0)) (hv : (v : HalfLine → ℝ) =ᵐ[μ] fun x ↦ f x)
    (B : ℝ) (hB : ∀ m n : ℕ, graphEnergy ((2:ℝ)^m) f n ≤ B) :
    ∃ u : SpaceOfForm, j u = v ∧ energy u u ≤ ∫ r in Ioi (0:ℝ), (deriv f r)^2 := by
  obtain ⟨u, hu, he⟩ := exists_form_energy_of_bdd_graphEnergy v f hf hv B hB
  exact ⟨u, hu, he.le⟩

end BCCK.ClosedHalfLineDyadicCompatibility
