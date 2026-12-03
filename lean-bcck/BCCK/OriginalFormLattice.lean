module
public import BCCK.OriginalAbsoluteCapacityTest
/-! # Genuine original-form lattice vectors and their squared-norm bound

Minimum and maximum are constructed from the proved absolute contraction in
the actual original heat-energy completion. Their same-measure L² values are
the literal scalar min/max; the parallelogram identity yields the shifted
lattice energy inequality. Ambient continuity uses genuine L² scalar calculus,
and density of the actual inclusion is derived from its resolvent completion.
No generator-domain truncation or bounded multiplier hypothesis is imposed.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
namespace BCCK.OriginalFormLattice
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
local notation "F" => OriginalHeatEnergy.Space μ p hp hn hmass hsym r C hu s
local notation "j" => OriginalHeatEnergy.inclusion μ p hp hn hmass hsym r C hu s

local notation "Abs" => OriginalAbsoluteCapacityTest.absolute μ p hp hn hmass hsym r C hu s
local notation "aLp" => OriginalAbsoluteCapacityTest.abs_lipschitz.compLp abs_zero

def minimum (u v : F) : F := (1/2 : ℝ) • (u+v-Abs (u-v))
def maximum (u v : F) : F := (1/2 : ℝ) • (u+v+Abs (u-v))
local notation "mn" => minimum μ p hp hn hmass hsym r C hu s
local notation "mx" => maximum μ p hp hn hmass hsym r C hu s

/-- The actual original shifted norm has the lattice energy inequality. -/
theorem norm_sq_sum_le (u v : F) : ‖mn u v‖^2+‖mx u v‖^2 ≤ ‖u‖^2+‖v‖^2 := by
  have hpar := parallelogram_law_with_norm ℝ (u+v) (Abs (u-v))
  have hq := parallelogram_law_with_norm ℝ u v
  have ha := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (OriginalAbsoluteCapacityTest.norm_absolute_le μ p hp hn hmass hsym r C hu s (u-v))
  have hm : ‖mn u v‖^2 = (1/4 : ℝ)*‖u+v-Abs (u-v)‖^2 := by
    rw [minimum,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    ring
  have hx : ‖mx u v‖^2 = (1/4 : ℝ)*‖u+v+Abs (u-v)‖^2 := by
    rw [maximum,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    ring
  nlinarith

theorem inclusion_absolute (u : F) : j (Abs u) = aLp (j u) := by
  apply Lp.ext
  exact (OriginalAbsoluteCapacityTest.absolute_ae μ p hp hn hmass hsym r C hu s u).trans
    (OriginalAbsoluteCapacityTest.abs_lipschitz.coeFn_compLp abs_zero (j u)).symm

theorem inclusion_minimum (u v : F) :
    j (mn u v) = (1/2 : ℝ) • (j u+j v-aLp (j u-j v)) := by
  rw [minimum,map_smul,map_sub,map_add,inclusion_absolute,map_sub]

theorem inclusion_maximum (u v : F) :
    j (mx u v) = (1/2 : ℝ) • (j u+j v+aLp (j u-j v)) := by
  rw [maximum,map_smul,map_add,map_add,inclusion_absolute,map_sub]

theorem minimum_ae (u v : F) :
    (j (mn u v) : X → ℝ) =ᵐ[μ] fun x ↦ min (j u x) (j v x) := by
  rw [inclusion_minimum]
  filter_upwards [Lp.coeFn_smul (1/2 : ℝ) (j u+j v-aLp (j u-j v)),
    Lp.coeFn_sub (j u+j v) (aLp (j u-j v)),Lp.coeFn_add (j u) (j v),
    OriginalAbsoluteCapacityTest.abs_lipschitz.coeFn_compLp abs_zero (j u-j v),
    Lp.coeFn_sub (j u) (j v)] with x h1 h2 h3 h4 h5
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply,Function.comp_apply] at *
  rw [h1,h2,h3,h4,h5]
  rcases le_total (j u x) (j v x) with h | h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem maximum_ae (u v : F) :
    (j (mx u v) : X → ℝ) =ᵐ[μ] fun x ↦ max (j u x) (j v x) := by
  rw [inclusion_maximum]
  filter_upwards [Lp.coeFn_smul (1/2 : ℝ) (j u+j v+aLp (j u-j v)),
    Lp.coeFn_add (j u+j v) (aLp (j u-j v)),Lp.coeFn_add (j u) (j v),
    OriginalAbsoluteCapacityTest.abs_lipschitz.coeFn_compLp abs_zero (j u-j v),
    Lp.coeFn_sub (j u) (j v)] with x h1 h2 h3 h4 h5
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply,Function.comp_apply] at *
  rw [h1,h2,h3,h4,h5]
  rcases le_total (j u x) (j v x) with h | h
  · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem minimum_eq_left (u v : F) (h : ∀ᵐ x ∂μ, j u x ≤ j v x) : mn u v = u := by
  apply OriginalHeatEnergy.injective_inclusion μ p hp hn hmass hsym r C hu s
  apply Lp.ext
  filter_upwards [minimum_ae μ p hp hn hmass hsym r C hu s u v,h] with x hx hy
  exact hx.trans (min_eq_left hy)

theorem maximum_eq_right (u v : F) (h : ∀ᵐ x ∂μ, j u x ≤ j v x) : mx u v = v := by
  apply OriginalHeatEnergy.injective_inclusion μ p hp hn hmass hsym r C hu s
  apply Lp.ext
  filter_upwards [maximum_ae μ p hp hn hmass hsym r C hu s u v,h] with x hx hy
  exact hx.trans (max_eq_right hy)

/-- Density is derived from the actual original resolvent-energy construction. -/
theorem denseRange_inclusion : DenseRange j := by
  exact ResolventEnergySpace.denseRange_completedInclusion _ _ _ _

theorem maximum_eq_left (u v : F) (h : ∀ᵐ x ∂μ, j v x ≤ j u x) : mx u v = u := by
  apply OriginalHeatEnergy.injective_inclusion μ p hp hn hmass hsym r C hu s
  apply Lp.ext
  filter_upwards [maximum_ae μ p hp hn hmass hsym r C hu s u v,h] with x hx hy
  exact hx.trans (max_eq_left hy)

theorem norm_maximum_zero_le (u : F) : ‖mx u 0‖ ≤ ‖u‖ := by
  have h := norm_sq_sum_le μ p hp hn hmass hsym r C hu s u 0
  simp only [norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  nlinarith [sq_nonneg ‖mn u 0‖]

theorem tendsto_inclusion_minimum
    (v : ℕ → OriginalHeatEnergy.Space μ p hp hn hmass hsym r C hu s) (u w : F)
    (hl : Tendsto (fun n ↦ j (v n)) atTop (𝓝 (j u))) :
    Tendsto (fun n ↦ j (mn (v n) w)) atTop (𝓝 (j (mn u w))) := by
  have ha : Continuous (aLp : Lp ℝ 2 μ → Lp ℝ 2 μ) :=
    OriginalAbsoluteCapacityTest.abs_lipschitz.continuous_compLp abs_zero
  have h : Continuous (fun f : Lp ℝ 2 μ ↦
      (1/2 : ℝ) • (f+j w-aLp (f-j w))) :=
    ((continuous_id.add (continuous_const (y := j w))).sub
      (ha.comp (continuous_id.sub (continuous_const (y := j w))))).const_smul (1/2 : ℝ)
  simpa only [inclusion_minimum,Function.comp_def] using h.continuousAt.tendsto.comp hl

theorem tendsto_inclusion_maximum
    (v : ℕ → OriginalHeatEnergy.Space μ p hp hn hmass hsym r C hu s) (u w : F)
    (hl : Tendsto (fun n ↦ j (v n)) atTop (𝓝 (j u))) :
    Tendsto (fun n ↦ j (mx (v n) w)) atTop (𝓝 (j (mx u w))) := by
  have ha : Continuous (aLp : Lp ℝ 2 μ → Lp ℝ 2 μ) :=
    OriginalAbsoluteCapacityTest.abs_lipschitz.continuous_compLp abs_zero
  have h : Continuous (fun f : Lp ℝ 2 μ ↦
      (1/2 : ℝ) • (f+j w+aLp (f-j w))) :=
    ((continuous_id.add (continuous_const (y := j w))).add
      (ha.comp (continuous_id.sub (continuous_const (y := j w))))).const_smul (1/2 : ℝ)
  simpa only [inclusion_maximum,Function.comp_def] using h.continuousAt.tendsto.comp hl
end BCCK.OriginalFormLattice
