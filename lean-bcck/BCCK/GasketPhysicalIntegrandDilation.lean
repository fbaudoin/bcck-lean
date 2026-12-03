module
public import BCCK.PhysicalIntegrandDilation
public import BCCK.GasketCanonicalSolutionDilation

@[expose] public section
open MeasureTheory
open scoped ENNReal NNReal BCCK.GasketDilationSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.GasketPhysicalIntegrandDilation
open GasketDilationSpace GasketConditionalSolutionDilation
open PhysicalIntegrandDilation

local instance : SigmaFinite GasketNormalizedMeasure.normalized := GasketNormalizedMeasure.sigmaFinite
local notation "μ" => GasketNormalizedMeasure.normalized
local notation "p" => GasketCanonicalHeat.kernel
local notation "hp" => GasketSourceHeatData.kernelProperties.measurable
local notation "hm" => GasketCanonicalSolutionDilation.mass_dilation
local notation "hscale" => GasketCanonicalSolutionDilation.heat_dilation

theorem time_pos (n : ℤ) : 0 < timeScale n := zpow_pos (by norm_num) _

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
  (n : ℤ) (u : (ℝ≥0 × Space) × Ω → ℝ) (T : ℝ≥0) (x : Space)

local notation "a" => timeScale n
local notation "b" => massScale n
local notation "S" => dilation n
local notation "A" => clockScale a (time_pos n)
local notation "old" => WhiteMildCompetitor.integrand p u (A*T) (S x)
local notation "new" => WhiteMildCompetitor.integrand p (rescaled S a (time_pos n) u) T x

omit [MeasurableSpace Ω] in
/-- The original scalar gasket coefficient scales at every real clock time, including both cutoff times. -/
theorem coefficient (q : ℝ × Ω) (y : Space) :
    old (clock a q, S y) = b⁻¹ * new (q, y) :=
  white_pointwise S a b (time_pos n) p (hscale n) u T x q y

/-- The signed original Riesz potential of the gasket coefficient carries the exact additional time power. -/
theorem signed_potential (α : ℝ) (hu : Measurable u) (q : ℝ × Ω) (y : Space) :
    AdmissibleJointFields.physical μ (K := RieszKernel.kernel α p) old (clock a q, S y) =
      (b⁻¹ * a^α) * AdmissibleJointFields.physical μ (K := RieszKernel.kernel α p) new (q,y) :=
  colored_physical_pointwise S a b (time_pos n) p (hscale n) u T x μ
    (mass_pos n) (hm n) hp α hu q y

/-- The actual white spatial sections on the original noise and on the transported noise. -/
theorem white (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
    (hold : MemLp old 2 (((GivenWhiteScalarIntegral.timeMeasure (A*T)).prod P).prod μ)) :
    let J := RieszNoiseDilation.whiteSpatial μ S b (mass_pos n) (hm n)
    let D' := IsonormalTimeTransport.data D (SpacetimeNoiseDilation.isometry a (time_pos n) J)
    let hnew := white_memLp S a b (time_pos n) p (hscale n) u T x μ (mass_pos n) (hm n) hold
    ∀ᵐ q ∂(GivenWhiteScalarIntegral.timeMeasure T).prod P,
      GivenWhiteScalarIntegral.field μ D (A*T) old hold (clock a q) =
        (b⁻¹ * Real.sqrt b) • J (GivenWhiteScalarIntegral.field μ D' T new hnew q) :=
  white_sections S a b (time_pos n) p (hscale n) u T x μ (mass_pos n) (hm n) D hold

/-- The actual colored spatial sections on the original noise and on the transported noise. -/
theorem colored (α : ℝ) (D : IsonormalData.Data (RieszSobolev.Sobolev μ α p hp) Ω P)
    (hu : Measurable u)
    (hold : MemLp (AdmissibleJointFields.physical μ (K := RieszKernel.kernel α p) old) 2
      (((GivenScalarIntegral.timeMeasure (A*T)).prod P).prod μ))
    (hadm : ∀ᵐ q ∂(GivenScalarIntegral.timeMeasure (A*T)).prod P,
      AdmissibleTests.Admissible μ (RieszKernel.kernel α p) (fun y ↦ old (q,y))) :
    let J := RieszNoiseDilation.spatial μ S a b (time_pos n) (mass_pos n) (hm n) p hp (hscale n) α
    let D' := IsonormalTimeTransport.data D (SpacetimeNoiseDilation.isometry a (time_pos n) J)
    let hnew := colored_memLp S a b (time_pos n) p (hscale n) u T x μ (mass_pos n) (hm n) hp α hu hold
    ∀ᵐ q ∂(GivenScalarIntegral.timeMeasure T).prod P,
      GivenScalarIntegral.field μ (RieszKernel.measurable α p hp) D (A*T) old hold (clock a q) =
        (b⁻¹ * (Real.sqrt b * a^α)) •
          J (GivenScalarIntegral.field μ (RieszKernel.measurable α p hp) D' T new hnew q) :=
  colored_sections S a b (time_pos n) p (hscale n) u T x μ
    (mass_pos n) (hm n) hp α D hu hold hadm

/-- The clock factor and the white spatial factor give the exact coupling in the source. -/
theorem white_factor (n : ℤ) (β : ℝ) :
    β * (Real.sqrt (timeScale n) * ((massScale n)⁻¹ * Real.sqrt (massScale n))) =
      intensity n 0 β := by
  rw [← white_intensity, Real.sqrt_mul (time_pos n).le]
  ring

/-- The clock factor and the colored spatial factor give the exact coupling in the source. -/
theorem colored_factor (n : ℤ) (α β : ℝ) :
    β * (Real.sqrt (timeScale n) * ((massScale n)⁻¹ *
      (Real.sqrt (massScale n) * (timeScale n)^α))) = intensity n α β := by
  rw [← colored_intensity]
  ring

end BCCK.GasketPhysicalIntegrandDilation
