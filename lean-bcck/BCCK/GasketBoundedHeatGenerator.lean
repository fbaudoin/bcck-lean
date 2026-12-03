module

public import BCCK.GasketBoundedHeatDerivative

/-! # Original generator values of bounded, square-integrable heat data -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketBoundedHeatGenerator
open GasketDilationSpace GasketDimensions GasketNormalizedMeasure GasketCanonicalHeat
open GasketCanonicalHeatDerivatives

local instance : SigmaFinite normalized := sigmaFinite

local notation "μ" => normalized
local notation "r" => (hausdorff/walk)
local notation "p" => GasketCanonicalHeat.kernel
local notation "H" => Lp ℝ 2 μ
local notation "S" => GasketCanonicalSemigroup.semigroup
local notation "T" => GasketHeatKernel.Semigroup.operator GasketCanonicalSemigroup.semigroup
local notation "P" => SourceSemigroupKernelSymmetry.extend T
local notation "j" => GasketEnergyHilbert.inclusion
local notation "G" => ClosedFormResolvent.generator j GasketRegularDirichletForm.dense_inclusion

/-- Positive-time canonical evolution has a genuine strong (L^2) derivative,
which is the value of the original unbounded generator. -/
theorem strong_derivative_graph (t : ℝ) (ht : 0 < t) (f : H) :
    ∃ g : H, HasDerivAt (fun s : ℝ ↦ P s f) g t ∧ (P t f,g) ∈ (G).graph := by
  obtain ⟨C,hC,hBound⟩ := uniform_upper_bound
  simp only [neg_div] at hBound
  have hc := orbitContinuous C hBound
  have hd := HeatOperatorDerivative.hasDerivAt_real_evolution_apply μ p
    measurable_kernel nonnegative_kernel integral_one symmetric_kernel r C hBound hc
    (fun s hs u hu x y ↦ chapman_kolmogorov s u hs hu x y) t ht f
  simp only [evolution_eq_canonical C hBound] at hd
  let g := HeatResolventComplexification.realPart μ
    (HeatOperatorDerivative.derivative μ p measurable_kernel nonnegative_kernel
      integral_one symmetric_kernel r C hBound hc
      (fun s hs u hu x y ↦ chapman_kolmogorov s u hs hu x y)
      t (HeatResolventComplexification.ofReal μ f))
  refine ⟨g,hd,?_⟩
  have hr := hd.scomp_of_eq 0 ((hasDerivAt_id (0:ℝ)).const_add t) (by simp)
  simp only [one_smul] at hr
  have hright : SemigroupGeneratorGraph.HasRightDerivative T (P t f) g := by
    apply hr.hasDerivWithinAt.congr_of_mem
    · intro a ha
      change T a.toNNReal (T t.toNNReal f) = T (t+a).toNNReal f
      rw [add_comm t a, Real.toNNReal_add ha ht.le]
      exact DFunLike.congr_fun ((S).add a.toNNReal t.toNNReal) f
    · exact le_rfl
  exact (ClosedFormResolvent.weak_graph j GasketRegularDirichletForm.dense_inclusion _ _).mpr
    ((S).associated _ _ |>.mp hright)

/-- The actual generator on square-integrable bounded data is represented by
the time derivative of the original kernel integral. -/
theorem generator_ae (t : ℝ) (ht : 0 < t) (f : Space → ℝ)
    (hf : Measurable f) (hf₂ : MemLp f 2 μ) (B : ℝ) (hB : ∀ y, |f y| ≤ B) :
    ∃ g : H, (P t (hf₂.toLp f),g) ∈ (G).graph ∧
      (g : Space → ℝ) =ᵐ[μ]
        (fun x ↦ ∫ y, deriv (fun s : ℝ ↦ p s x y) t * f y ∂μ) := by
  let F := hf₂.toLp f
  obtain ⟨g,hd,hg⟩ := strong_derivative_graph t ht F
  refine ⟨g,hg,?_⟩
  let h : ℕ → ℝ := fun n ↦ 1/((n:ℝ)+1)
  have hh : ∀ n, 0 < h n := fun n ↦ by dsimp [h]; positivity
  have hlim : Tendsto h atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall hh⟩
  let U : ℕ → H := fun n ↦ (h n)⁻¹ • (P (t+h n) F-P t F)
  have hU : Tendsto U atTop (𝓝 g) := hd.tendsto_slope_zero_right.comp hlim
  have hP (s : ℝ) (hs : 0 < s) : (P s F : Space → ℝ) =ᵐ[μ] fun x ↦ ∫ y, p s x y*f y ∂μ := by
    apply (GasketHeatKernel.operator_ae S s hs F).trans
    apply Eventually.of_forall
    intro x
    apply integral_congr_ae
    filter_upwards [hf₂.coeFn_toLp] with y hy
    rw [show F y=f y from hy]
  have hEach (n : ℕ) : ∀ᵐ x ∂μ, U n x =
      (h n)⁻¹ * ((∫ y, p (t+h n) x y*f y ∂μ) - ∫ y, p t x y*f y ∂μ) := by
    filter_upwards [Lp.coeFn_smul (h n)⁻¹ (P (t+h n) F-P t F),
      Lp.coeFn_sub (P (t+h n) F) (P t F),
      hP (t+h n) (add_pos ht (hh n)),hP t ht] with x hsm hsub hu hv
    change (((h n)⁻¹ • (P (t+h n) F-P t F) : H) : Space → ℝ) x = _
    rw [hsm,Pi.smul_apply,hsub,Pi.sub_apply,smul_eq_mul,hu,hv]
  apply (NestedL2Sections.ae_eq_of_L2_limit μ U g _ hU ?_).symm
  filter_upwards [ae_all_iff.mpr hEach] with x hx
  have hpoint := (GasketBoundedHeatDerivative.hasDerivAt_heat_integral t ht x f hf B hB).2
  have htend := hpoint.tendsto_slope_zero_right.comp hlim
  apply htend.congr'
  exact Eventually.of_forall (fun n ↦ (hx n).symm)

end BCCK.GasketBoundedHeatGenerator
