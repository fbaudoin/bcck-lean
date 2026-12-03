module
public import BCCK.RieszRadialIntegrability
public import BCCK.EuclideanSourceGeometry
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! # The exact spectral integrability condition for the Euclidean Riesz density -/

@[expose] public section
open MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanRieszSpectralCondition

open EuclideanSourceGeometry
variable (n : ℕ)

/-- The expression in the strengthened spectral condition, for physical spatial
covariance exponent (4\alpha-n) and the separate regularity parameter (a). -/
def density (α a : ℝ) (ξ : Space n) : ℝ :=
  ‖ξ‖^(-4*α) / (1+‖ξ‖^2)^(1-a)

/-- Near zero the Riesz deficit is positive. At infinity the strengthened
spectral condition is exactly the strict inequality (a<(2+4\alpha-n)/2). -/
theorem integrable_iff (hn : 0 < n) (α a : ℝ)
    (hgap : 0 < (n:ℝ)-4*α) (ha : a ≤ 1) :
    Integrable (density n α a) (volume : Measure (Space n)) ↔ a < (2+4*α-n)/2 := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have : Nontrivial (Space n) := inferInstance
  let g : ℝ → ℝ := fun r ↦ r^(-4*α) / (1+r^2)^(1-a)
  change Integrable (fun x : Space n ↦ g ‖x‖) _ ↔ _
  rw [integrable_fun_norm_addHaar (volume : Measure (Space n)) (f := g)]
  have hprofile : EqOn (fun r : ℝ ↦ r^(Module.finrank ℝ (Space n)-1) • g r)
      (RieszRadialIntegrability.profile ((n:ℝ)-4*α) (1-a)) (Ioi 0) := by
    intro r hr
    change 0 < r at hr
    change r^(Module.finrank ℝ (Space n)-1) * (r^(-4*α)/(1+r^2)^(1-a)) =
      r^((n:ℝ)-4*α-1)/(1+r^2)^(1-a)
    rw [finrank_euclideanSpace,Fintype.card_fin,← mul_div_assoc,← Real.rpow_natCast,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn.ne'),Nat.cast_one,← Real.rpow_add hr]
    congr 2
    ring
  rw [integrableOn_congr_fun hprofile measurableSet_Ioi,
    RieszRadialIntegrability.integrableOn_iff _ _ hgap (sub_nonneg.mpr ha)]
  constructor <;> intro h <;> linarith

/-- The attainable pairs of strict orders under the strengthened spectral condition
have precisely the source's two limiting exponents for this Riesz density. -/
theorem strict_orders_iff (hn : 0 < n) (α δt δx : ℝ)
    (hgap : 0 < (n:ℝ)-4*α) (hgap₂ : (n:ℝ)-4*α < 2) :
    (∃ a ∈ Ioc (0:ℝ) 1, Integrable (density n α a) (volume : Measure (Space n)) ∧
      δt < a/2 ∧ δx < a) ↔ δt < (2+4*α-n)/4 ∧ δx < (2+4*α-n)/2 := by
  constructor
  · rintro ⟨a,ha,hi,ht,hx⟩
    have h := (integrable_iff n hn α a hgap ha.2).mp hi
    exact ⟨by linarith,hx.trans h⟩
  · rintro ⟨ht,hx⟩
    let L := (2+4*α-(n:ℝ))/2
    let m := max 0 (max (2*δt) δx)
    let a := (L+m)/2
    have hL : 0 < L := by dsimp [L]; linarith
    have hL₁ : L < 1 := by dsimp [L]; linarith
    have hm₀ : 0 ≤ m := le_max_left _ _
    have hm : m < L := max_lt hL (max_lt (by dsimp [L]; linarith) hx)
    have hapos : 0 < a := by dsimp [a]; linarith
    have hal : a < L := by dsimp [a]; linarith
    have hma : m < a := by dsimp [a]; linarith
    have ha₁ : a ≤ 1 := hal.le.trans hL₁.le
    have ht' : 2*δt < a := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hma)
    have hx' : δx < a := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hma)
    exact ⟨a,⟨hapos,ha₁⟩,(integrable_iff n hn α a hgap ha₁).mpr hal,by linarith,hx'⟩

end BCCK.EuclideanRieszSpectralCondition
