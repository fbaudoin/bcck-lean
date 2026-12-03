module

public import BCCK.L2Indicator

/-! # Original-measure zero extension from restricted L²

Measurable finite-horizon restriction requires no global square-integrability
assumption. Actual zero extension is constructed isometrically from restricted
Lp classes and their original representatives.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace BCCK.L2ZeroExtension
variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {μ : Measure A}

omit [NormedSpace ℝ E] in
/-- Genuine global L² membership of the zero extension of any local L² class. -/
theorem memLp_indicator (S : Set A) (hS : MeasurableSet S) (f : Lp E 2 (μ.restrict S)) :
    MemLp (S.indicator f) 2 μ :=
  (memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr (Lp.memLp f)

/-- Actual zero extension as a linear map between the original restricted and full measure. -/
def linear (S : Set A) (hS : MeasurableSet S) : Lp E 2 (μ.restrict S) →ₗ[ℝ] Lp E 2 μ where
  toFun f := (memLp_indicator S hS f).toLp (S.indicator f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_indicator S hS (f + g)).coeFn_toLp,
      (memLp_indicator S hS f).coeFn_toLp, (memLp_indicator S hS g).coeFn_toLp,
      (ae_restrict_iff' hS).mp (Lp.coeFn_add f g),
      Lp.coeFn_add ((memLp_indicator S hS f).toLp (S.indicator f))
        ((memLp_indicator S hS g).toLp (S.indicator g))] with x hsum hf hg hfg hadd
    rw [hsum, hadd, Pi.add_apply, hf, hg]
    by_cases hx : x ∈ S
    · simp only [indicator_of_mem hx, hfg hx, Pi.add_apply]
    · simp only [indicator_of_notMem hx, add_zero]
  map_smul' r f := by
    apply Lp.ext
    filter_upwards [(memLp_indicator S hS (r • f)).coeFn_toLp,
      (memLp_indicator S hS f).coeFn_toLp, (ae_restrict_iff' hS).mp (Lp.coeFn_smul r f),
      Lp.coeFn_smul r ((memLp_indicator S hS f).toLp (S.indicator f))] with x hsmul hf hr hout
    simp only [RingHom.id_apply]
    rw [hsmul, hout, Pi.smul_apply, hf]
    by_cases hx : x ∈ S
    · simp only [indicator_of_mem hx, hr hx, Pi.smul_apply]
    · simp only [indicator_of_notMem hx, smul_zero]

/-- The output keeps the actual zero-extended input representative. -/
theorem linear_ae (S : Set A) (hS : MeasurableSet S) (f : Lp E 2 (μ.restrict S)) :
    (linear S hS f : A → E) =ᵐ[μ] S.indicator f := (memLp_indicator S hS f).coeFn_toLp

/-- The global norm equals the original restricted-measure norm exactly. -/
theorem norm_linear (S : Set A) (hS : MeasurableSet S) (f : Lp E 2 (μ.restrict S)) :
    ‖linear S hS f‖ = ‖f‖ := by
  rw [linear, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def,
    eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet]

/-- Actual isometric zero extension; no finite-total-measure or global-energy premise. -/
def extension (S : Set A) (hS : MeasurableSet S) : Lp E 2 (μ.restrict S) →ₗᵢ[ℝ] Lp E 2 μ where
  __ := linear S hS
  norm_map' := norm_linear S hS

/-- The isometric extension keeps its literal zero-extended representative. -/
theorem extension_ae (S : Set A) (hS : MeasurableSet S) (f : Lp E 2 (μ.restrict S)) :
    (extension S hS f : A → E) =ᵐ[μ] S.indicator f := linear_ae S hS f

/-- Literal original-measure zero-extension representative for arbitrary restricted-integrable input data. -/
theorem extension_toLp_ae (S : Set A) (hS : MeasurableSet S) (f : A → E)
    (hf : MemLp f 2 (μ.restrict S)) :
    (extension S hS (hf.toLp f) : A → E) =ᵐ[μ] S.indicator f := by
  filter_upwards [extension_ae S hS (hf.toLp f), (ae_restrict_iff' hS).mp hf.coeFn_toLp]
    with x he hx
  rw [he]
  by_cases hxs : x ∈ S
  · simp only [indicator_of_mem hxs, hx hxs]
  · simp only [indicator_of_notMem hxs]

/-- Original global-to-local restriction is a genuine continuous contraction. -/
def restriction (S : Set A) : Lp E 2 μ →L[ℝ] Lp E 2 (μ.restrict S) :=
  Lp.LpToLpOfMeasureLeSMul (by simp : (1 : ℝ≥0∞) ≠ ∞)
    (by simpa using Measure.restrict_le_self (μ := μ) (s := S))

/-- Actual zero extension after actual restriction gives exactly the original indicator contraction. -/
theorem extension_restriction (S : Set A) (hS : MeasurableSet S) (f : Lp E 2 μ) :
    extension S hS (restriction S f) = L2Indicator.contraction S hS f := by
  apply Lp.ext
  have hres : (restriction S f : A → E) =ᵐ[μ.restrict S] f :=
    Lp.coeFn_LpToLpOfMeasureLeSMul _ _ f
  filter_upwards [extension_ae S hS (restriction S f), L2Indicator.contraction_ae S hS f,
    (ae_restrict_iff' hS).mp hres] with x he hc hr
  rw [he, hc]
  by_cases hx : x ∈ S
  · simp only [indicator_of_mem hx, hr hx]
  · simp only [indicator_of_notMem hx]

end BCCK.L2ZeroExtension
