module
public import BCCK.WhiteMildCompetitor
public import BCCK.ColoredMildCompetitor
public import BCCK.RieszNoiseDilation

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.PhysicalIntegrandDilation

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (S : X ≃ᵐ X) (a b : ℝ) (ha : 0 < a)
  (p : ℝ → X → X → ℝ)
  (hscale : ∀ t > 0, ∀ x y, p (a*t) (S x) (S y) = b⁻¹ * p t x y)

abbrev clockScale : ℝ≥0 := ⟨a, ha.le⟩

def rescaled (u : (ℝ≥0 × X) × Ω → ℝ) : (ℝ≥0 × X) × Ω → ℝ :=
  fun q ↦ u ((clockScale a ha * q.1.1, S q.1.2), q.2)

def clock (q : ℝ × Ω) : ℝ × Ω := (a * q.1, q.2)

variable (u : (ℝ≥0 × X) × Ω → ℝ) (T : ℝ≥0) (x : X)

local notation "A" => clockScale a ha
local notation "old" => WhiteMildCompetitor.integrand p u (A*T) (S x)
local notation "new" => WhiteMildCompetitor.integrand p (rescaled S a ha u) T x

include hscale in
omit [MeasurableSpace Ω] in
theorem white_pointwise (q : ℝ × Ω) (y : X) :
    old (clock a q, S y) = b⁻¹ * new (q, y) := by
  have hT : (((A * T : ℝ≥0) : ℝ)) = a * (T : ℝ) := rfl
  have ht : (a * q.1).toNNReal = A * q.1.toNNReal := by
    rw [Real.toNNReal_mul ha.le]
    congr 1
    exact Subtype.ext (Real.coe_toNNReal _ ha.le)
  have hi : a * q.1 ∈ Ioo (0 : ℝ) (a * (T : ℝ)) ↔ q.1 ∈ Ioo (0 : ℝ) (T : ℝ) := by
    simp only [mem_Ioo, mul_pos_iff_of_pos_left ha, mul_lt_mul_iff_right₀ ha]
  change (if a*q.1 ∈ Ioo (0 : ℝ) (↑(A*T)) then
      p (↑(A*T)-a*q.1) (S x) (S y) else 0) * u (((a*q.1).toNNReal, S y), q.2) =
    b⁻¹ * ((if q.1 ∈ Ioo (0 : ℝ) (T : ℝ) then p (↑T-q.1) x y else 0) *
      u ((A*q.1.toNNReal, S y), q.2))
  simp only [hT, hi, ht]
  by_cases hq : q.1 ∈ Ioo (0 : ℝ) (T : ℝ)
  · rw [ite_eq_left hq, ite_eq_left hq, ← mul_sub, hscale _ (sub_pos.mpr hq.2), mul_assoc]
  · rw [ite_eq_right hq, ite_eq_right hq, zero_mul, mul_zero]

include hscale in
omit [MeasurableSpace Ω] in
theorem colored_pointwise (q : ℝ × Ω) (y : X) :
    ColoredMildCompetitor.integrand p u (A*T) (S x) (clock a q, S y) =
      b⁻¹ * ColoredMildCompetitor.integrand p (rescaled S a ha u) T x (q, y) :=
  white_pointwise S a b ha p hscale u T x q y

variable (μ : Measure X) (hb : 0 < b) (hm : μ = ENNReal.ofReal b • μ.map S)
  (hp : Measurable (fun z : ℝ × (X × X) ↦ p z.1 z.2.1 z.2.2)) (α : ℝ)

local notation "RK" => RieszKernel.kernel α p
local notation "hK" => RieszKernel.measurable α p hp
local notation "c" => ENNReal.ofReal (a^α*b⁻¹)
local notation "m" => ENNReal.ofReal b
local notation "hcov" => HeatDilationRiesz.kernel_dilated p hp S S.measurable a b ha hb hscale α

theorem measurable_rescaled (hu : Measurable u) : Measurable (rescaled S a ha u) :=
  hu.comp (show Measurable (fun q : (ℝ≥0 × X) × Ω ↦
    ((clockScale a ha * q.1.1, S q.1.2), q.2)) from
      ((measurable_const.mul measurable_fst.fst).prodMk
        (S.measurable.comp measurable_fst.snd)).prodMk measurable_snd)

include hp in
theorem measurable_section (hu : Measurable u) (q : ℝ × Ω) :
    Measurable (fun y : X ↦ new (q, y)) := by
  have h₁ : Measurable (fun y : X ↦ (q.1,y)) :=
    measurable_const.prodMk measurable_id
  have h₂ : Measurable (fun y : X ↦ ((q.1.toNNReal,y),q.2)) :=
    (measurable_const.prodMk measurable_id).prodMk measurable_const
  exact ((AdditiveHeatConvolution.measurable_kernel p hp T x).comp h₁).mul
    ((measurable_rescaled S a ha u hu).comp h₂)

include hm hp hscale hb in
theorem colored_physical_pointwise (hu : Measurable u) (q : ℝ × Ω) (y : X) :
    AdmissibleJointFields.physical μ (K := RK) old (clock a q, S y) =
      (b⁻¹ * a^α) * AdmissibleJointFields.physical μ (K := RK) new (q, y) := by
  let f := fun z : X ↦ new (q, z)
  have hf : Measurable f := measurable_section S a ha p u T x hp hu q
  have he : (m*c).toReal = a^α := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb.le,
      ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg ha.le _) (inv_nonneg.mpr hb.le))]
    field_simp
  have hstep (z : X) : old (clock a q, z) = b⁻¹ * f (S.symm z) := by
    simpa [f] using white_pointwise S a b ha p hscale u T x q (S.symm z)
  change (∫ z, (RK (S y) z).toReal * old (clock a q, z) ∂μ) =
    (b⁻¹ * a^α) * AdmissiblePotential.potential μ RK f y
  simp_rw [hstep, mul_left_comm _ b⁻¹]
  rw [integral_const_mul]
  change b⁻¹ * AdmissiblePotential.potential μ RK (f ∘ S.symm) (S y) = _
  rw [AdmissibleCovarianceDilation.potential μ S m hm RK hK c hcov f hf y, he, mul_assoc]


theorem map_time :
    Measure.map (fun s : ℝ ↦ a*s) (GivenScalarIntegral.timeMeasure T) =
      ENNReal.ofReal a⁻¹ • GivenScalarIntegral.timeMeasure (A*T) := by
  have hpre : (fun s : ℝ ↦ a*s) ⁻¹' Ioc (0 : ℝ) (↑(A*T)) = Ioc (0 : ℝ) (T : ℝ) := by
    ext s
    change (0 < a*s ∧ a*s ≤ a*(T : ℝ)) ↔ (0 < s ∧ s ≤ (T : ℝ))
    simp only [mul_pos_iff_of_pos_left ha, mul_le_mul_iff_right₀ ha]
  have hmeas : Measurable (fun s : ℝ ↦ a*s) := by fun_prop
  have he := Measure.restrict_map (μ := (volume : Measure ℝ)) hmeas
    (measurableSet_Ioc (a := (0:ℝ)) (b := ↑(A*T)))
  rw [hpre] at he
  simp only [GivenScalarIntegral.timeMeasure, ← he, Real.map_volume_mul_left ha.ne',
    abs_of_pos (inv_pos.mpr ha), Measure.restrict_smul]

theorem map_clock {P : Measure Ω} [SFinite P] :
    Measure.map (clock a) ((GivenScalarIntegral.timeMeasure T).prod P) =
      ENNReal.ofReal a⁻¹ • (GivenScalarIntegral.timeMeasure (A*T)).prod P := by
  change Measure.map (Prod.map (fun s : ℝ ↦ a*s) id)
    ((GivenScalarIntegral.timeMeasure T).prod P) = _
  have hmeas : Measurable (fun s : ℝ ↦ a*s) := by fun_prop
  rw [← Measure.map_prod_map _ _ hmeas measurable_id,
    map_time a ha T, Measure.map_id, Measure.prod_smul_left]

theorem clock_qmp {P : Measure Ω} [SFinite P] :
    QuasiMeasurePreserving (clock a) ((GivenScalarIntegral.timeMeasure T).prod P)
      ((GivenScalarIntegral.timeMeasure (A*T)).prod P) := by
  refine ⟨((measurable_const.mul measurable_fst).prodMk measurable_snd : Measurable (clock a)), ?_⟩
  rw [map_clock a ha T]
  exact Measure.smul_absolutelyContinuous

include hm hb in
theorem map_space : Measure.map S μ = ENNReal.ofReal b⁻¹ • μ := by
  calc
    _ = (ENNReal.ofReal b⁻¹ * ENNReal.ofReal b) • μ.map S := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hb.le), inv_mul_cancel₀ hb.ne', ENNReal.ofReal_one, one_smul]
    _ = _ := by rw [mul_smul, ← hm]

include hm hb in
theorem spatial_qmp : QuasiMeasurePreserving S μ μ := by
  refine ⟨S.measurable, ?_⟩
  rw [map_space S b μ hb hm]
  exact Measure.smul_absolutelyContinuous

include hm hb in
theorem map_joint [SFinite μ] {P : Measure Ω} [SFinite P] :
    Measure.map (Prod.map (clock a) S) (((GivenScalarIntegral.timeMeasure T).prod P).prod μ) =
      (ENNReal.ofReal a⁻¹ * ENNReal.ofReal b⁻¹) •
        (((GivenScalarIntegral.timeMeasure (A*T)).prod P).prod μ) := by
  rw [← Measure.map_prod_map _ _ ((clock_qmp a ha T (P := P)).measurable) S.measurable,
    map_clock a ha T, map_space S b μ hb hm, Measure.prod_smul_left,
    Measure.prod_smul_right, mul_smul]

include hm hb in
theorem pull_memLp [SFinite μ] {P : Measure Ω} [SFinite P] (F : (ℝ × Ω) × X → ℝ)
    (hF : MemLp F 2 (((GivenScalarIntegral.timeMeasure (A*T)).prod P).prod μ)) :
    MemLp (F ∘ Prod.map (clock a) S) 2 (((GivenScalarIntegral.timeMeasure T).prod P).prod μ) := by
  have hmF : MemLp F 2 (Measure.map (Prod.map (clock a) S)
      (((GivenScalarIntegral.timeMeasure T).prod P).prod μ)) := by
    rw [map_joint S a b ha T μ hb hm]
    exact hF.smul_measure (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  exact hmF.comp_of_map (((clock_qmp a ha T (P := P)).measurable.comp measurable_fst)
    |>.prodMk (S.measurable.comp measurable_snd)).aemeasurable


variable [SigmaFinite μ] {P : Measure Ω} [SFinite P]

include hm hb hscale in
theorem white_memLp
    (hF : MemLp old 2 (((GivenWhiteScalarIntegral.timeMeasure (A*T)).prod P).prod μ)) :
    MemLp new 2 (((GivenWhiteScalarIntegral.timeMeasure T).prod P).prod μ) := by
  have hl := (pull_memLp S a b ha T μ hb hm old hF).const_smul b
  change MemLp new 2 (((GivenScalarIntegral.timeMeasure T).prod P).prod μ)
  convert hl using 1
  funext q
  change new (q.1,q.2) = b * old (clock a q.1, S q.2)
  rw [white_pointwise S a b ha p hscale u T x q.1 q.2, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]

include hm hb hp hscale in
theorem colored_memLp (hu : Measurable u)
    (hF : MemLp (AdmissibleJointFields.physical μ (K := RK) old) 2
      (((GivenScalarIntegral.timeMeasure (A*T)).prod P).prod μ)) :
    MemLp (AdmissibleJointFields.physical μ (K := RK) new) 2
      (((GivenScalarIntegral.timeMeasure T).prod P).prod μ) := by
  let k : ℝ := b⁻¹ * a^α
  have hk : 0 < k := mul_pos (inv_pos.mpr hb) (Real.rpow_pos_of_pos ha _)
  have hl := (pull_memLp S a b ha T μ hb hm _ hF).const_smul k⁻¹
  convert hl using 1
  funext q
  change AdmissibleJointFields.physical μ (K := RK) new (q.1,q.2) =
    k⁻¹ * AdmissibleJointFields.physical μ (K := RK) old (clock a q.1, S q.2)
  rw [colored_physical_pointwise S a b ha p hscale u T x μ hb hm hp α hu q.1 q.2,
    ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]

include hm hb hp hscale in
theorem colored_admissible (hu : Measurable u)
    (hF : ∀ᵐ q ∂(GivenScalarIntegral.timeMeasure (A*T)).prod P,
      AdmissibleTests.Admissible μ RK (fun y ↦ old (q,y))) :
    ∀ᵐ q ∂(GivenScalarIntegral.timeMeasure T).prod P,
      AdmissibleTests.Admissible μ RK (fun y ↦ new (q,y)) := by
  filter_upwards [(clock_qmp a ha T).ae hF] with q hq
  let f := fun y : X ↦ new (q,y)
  have hf : Measurable f := measurable_section S a ha p u T x hp hu q
  refine ⟨hf, ?_⟩
  have hrow : (fun y ↦ old (clock a q, y)) = b⁻¹ • (f ∘ S.symm) := by
    funext y
    simpa [f] using white_pointwise S a b ha p hscale u T x q (S.symm y)
  have henergy := hq.2
  rw [hrow, AdmissibleTests.energy_smul, AdmissibleCovarianceDilation.energy μ S m hm RK hK c hcov f hf,
    ← mul_assoc] at henergy
  have hcoef : (ENNReal.ofReal |b⁻¹|) ^ 2 * (m * (m*c)^2) ≠ 0 := by
    have hc0 := (ENNReal.ofReal_pos.mpr (mul_pos (Real.rpow_pos_of_pos ha α) (inv_pos.mpr hb))).ne'
    have hm0 := (ENNReal.ofReal_pos.mpr hb).ne'
    exact mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero hb.ne'))).ne')
      (mul_ne_zero hm0 (pow_ne_zero _ (mul_ne_zero hm0 hc0)))
  exact ENNReal.lt_top_of_mul_ne_top_right henergy.ne hcoef



include hm hb hscale in
theorem white_sections (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
    (hF : MemLp old 2 (((GivenWhiteScalarIntegral.timeMeasure (A*T)).prod P).prod μ)) :
    let J := RieszNoiseDilation.whiteSpatial μ S b hb hm
    let D' := IsonormalTimeTransport.data D (SpacetimeNoiseDilation.isometry a ha J)
    let hF' := white_memLp S a b ha p hscale u T x μ hb hm hF
    ∀ᵐ q ∂(GivenWhiteScalarIntegral.timeMeasure T).prod P,
      GivenWhiteScalarIntegral.field μ D (A*T) old hF (clock a q) =
        (b⁻¹ * Real.sqrt b) • J (GivenWhiteScalarIntegral.field μ D' T new hF' q) := by
  dsimp only
  let J := RieszNoiseDilation.whiteSpatial μ S b hb hm
  let D' := IsonormalTimeTransport.data D (SpacetimeNoiseDilation.isometry a ha J)
  let hF' := white_memLp S a b ha p hscale u T x μ hb hm hF
  have ho := GivenWhiteScalarIntegral.field_sections μ D (A*T) old hF
  have hn := GivenWhiteScalarIntegral.field_sections μ D' T new hF'
  have hsymm : QuasiMeasurePreserving S.symm μ μ := by
    refine ⟨S.symm.measurable, ?_⟩
    rw [MeasuredHeatDilation.inverse_map μ S b hm]
    exact Measure.smul_absolutelyContinuous
  filter_upwards [(clock_qmp a ha T).ae ho, hn] with q hq hq'
  apply Lp.ext
  let g := GivenWhiteScalarIntegral.field μ D' T new hF' q
  have hJ := RieszNoiseDilation.whiteSpatial_ae μ S b hb hm g
  have hsmul := Lp.coeFn_smul (b⁻¹ * Real.sqrt b) (J g)
  filter_upwards [hq, hsymm.ae hq', hJ, hsmul] with y hy hy' hyJ hys
  have hs := white_pointwise S a b ha p hscale u T x q (S.symm y)
  rw [S.apply_symm_apply] at hs
  change old (clock a q, y) = _ at hy
  change new (q, S.symm y) = g (S.symm y) at hy'
  change (J g : X → ℝ) y = (Real.sqrt b)⁻¹ * g (S.symm y) at hyJ
  change _ = (b⁻¹ * Real.sqrt b) * (J g : X → ℝ) y at hys
  rw [← hy, hys, hyJ, hs, hy']
  have hsqrt : Real.sqrt b ≠ 0 := (Real.sqrt_pos.2 hb).ne'
  rw [← mul_assoc, mul_assoc b⁻¹, mul_inv_cancel₀ hsqrt, mul_one]

include hm hb hp hscale in
theorem colored_sections (D : IsonormalData.Data (RieszSobolev.Sobolev μ α p hp) Ω P)
    (hu : Measurable u)
    (hF : MemLp (AdmissibleJointFields.physical μ (K := RK) old) 2
      (((GivenScalarIntegral.timeMeasure (A*T)).prod P).prod μ))
    (hadm : ∀ᵐ q ∂(GivenScalarIntegral.timeMeasure (A*T)).prod P,
      AdmissibleTests.Admissible μ RK (fun y ↦ old (q,y))) :
    let J := RieszNoiseDilation.spatial μ S a b ha hb hm p hp hscale α
    let D' := IsonormalTimeTransport.data D (SpacetimeNoiseDilation.isometry a ha J)
    let hF' := colored_memLp S a b ha p hscale u T x μ hb hm hp α hu hF
    ∀ᵐ q ∂(GivenScalarIntegral.timeMeasure T).prod P,
      GivenScalarIntegral.field μ hK D (A*T) old hF (clock a q) =
        (b⁻¹ * (Real.sqrt b * a^α)) •
          J (GivenScalarIntegral.field μ hK D' T new hF' q) := by
  dsimp only
  let J := RieszNoiseDilation.spatial μ S a b ha hb hm p hp hscale α
  let D' := IsonormalTimeTransport.data D (SpacetimeNoiseDilation.isometry a ha J)
  let hF' := colored_memLp S a b ha p hscale u T x μ hb hm hp α hu hF
  have hnew := colored_admissible S a b ha p hscale u T x μ hb hm hp α hu hadm
  have ho := GivenScalarIntegral.field_sections μ hK D (A*T) old hF hadm
  have hn := GivenScalarIntegral.field_sections μ hK D' T new hF' hnew
  change ∀ᵐ q ∂(GivenScalarIntegral.timeMeasure (A*T)).prod P, _ at ho
  change ∀ᵐ q ∂(GivenScalarIntegral.timeMeasure T).prod P, _ at hn
  filter_upwards [(clock_qmp a ha T).ae ho, hn] with q hq hq'
  obtain ⟨hqo, hqo'⟩ := hq
  obtain ⟨hqn, hqn'⟩ := hq'
  let f : RieszSobolev.TestSpace μ α p hp := ⟨fun y ↦ new (q,y), hqn⟩
  let g : RieszSobolev.TestSpace μ α p hp := ⟨fun y ↦ old (clock a q,y), hqo⟩
  let Q := RieszNoiseDilation.test μ S a b ha hb hm p hp hscale α
  let E := RieszSobolev.embed μ α p hp
  change GivenScalarIntegral.field μ hK D (A*T) old hF (clock a q) = E g at hqo'
  change GivenScalarIntegral.field μ hK D' T new hF' q = E f at hqn'
  have hgf : g = b⁻¹ • Q f := by
    apply Subtype.ext
    funext y
    change old (clock a q, y) = b⁻¹ * new (q,S.symm y)
    simpa using white_pointwise S a b ha p hscale u T x q (S.symm y)
  have hJ : J (E f) = (Real.sqrt b * a^α)⁻¹ • E (Q f) :=
    RieszNoiseDilation.spatial_embed μ S a b ha hb hm p hp hscale α f
  have hcoef : Real.sqrt b * a^α ≠ 0 :=
    (mul_pos (Real.sqrt_pos.2 hb) (Real.rpow_pos_of_pos ha _)).ne'
  change GivenScalarIntegral.field μ hK D (A*T) old hF (clock a q) =
    (b⁻¹ * (Real.sqrt b * a^α)) • J (GivenScalarIntegral.field μ hK D' T new hF' q)
  rw [hqo', hqn', hgf, map_smul, hJ, smul_smul, mul_assoc, mul_inv_cancel₀ hcoef, mul_one]

end BCCK.PhysicalIntegrandDilation
