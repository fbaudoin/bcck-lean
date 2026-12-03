module
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Restrict

/-! # The timewise spatial essential extrema used for caloric cylinders -/

@[expose] public section
open Filter MeasureTheory Set
open scoped Topology ENNReal
noncomputable section

namespace BCCK.CaloricWindowBounds

variable {X : Type*} [MeasurableSpace X]

/-- The filter expresses a spatial almost-everywhere claim for every time
in the interval. It does not discard any exceptional set of times. -/
def window (μ : Measure X) (I : Set ℝ) (U : Set X) : Filter (ℝ × X) :=
  ⨆ t : I, (ae (μ.restrict U)).map (fun x ↦ (t.val, x))

theorem eventually_window {μ : Measure X} {I : Set ℝ} {U : Set X} {P : ℝ × X → Prop} :
    (∀ᶠ a in window μ I U, P a) ↔ ∀ t ∈ I, ∀ᵐ x ∂μ.restrict U, P (t,x) := by
  simp [window, eventually_iSup, eventually_map, Subtype.forall]

instance window_countableInter (μ : Measure X) (I : Set ℝ) (U : Set X) :
    CountableInterFilter (window μ I U) := by
  constructor
  intro S hS hSwin
  apply eventually_window.mpr
  intro t ht
  apply (eventually_countable_ball hS).mpr
  intro s hs
  exact eventually_window.mp (hSwin s hs) t ht

theorem neBot (μ : Measure X) {I : Set ℝ} {U : Set X} (hI : I.Nonempty)
    (hU : μ U ≠ 0) : NeBot (window μ I U) := by
  obtain ⟨t, ht⟩ := hI
  have hμ : μ.restrict U ≠ 0 := mt Measure.restrict_eq_zero.mp hU
  let : (ae (μ.restrict U)).NeBot := ae_neBot.mpr hμ
  apply neBot_of_le (f := (ae (μ.restrict U)).map (fun x ↦ (t,x)))
  exact le_iSup (fun t : I ↦ (ae (μ.restrict U)).map (fun x ↦ (t.val,x))) ⟨t,ht⟩

theorem mono (μ : Measure X) {I J : Set ℝ} {U V : Set X} (hI : I ⊆ J) (hU : U ⊆ V) :
    window μ I U ≤ window μ J V := by
  intro S hS
  apply eventually_window.mpr
  intro t ht
  exact (eventually_window.mp hS t (hI ht)).filter_mono
    (ae_mono (Measure.restrict_mono hU le_rfl))

variable {A : Type*}

/-- A bound on both sides is required for the real essential extrema. -/
def Bounded (F : Filter A) (u : A → ℝ) : Prop :=
  F.IsBoundedUnder (· ≤ ·) u ∧ F.IsBoundedUnder (· ≥ ·) u

def osc (F : Filter A) (u : A → ℝ) : ℝ := F.limsup u - F.liminf u

theorem bounded_mono {F G : Filter A} {u : A → ℝ} (hFG : F ≤ G) (h : Bounded G u) :
    Bounded F u := by
  obtain ⟨⟨hi,hhi⟩,⟨lo,hlo⟩⟩ := h
  exact ⟨⟨hi, hhi.filter_mono hFG⟩, ⟨lo, hlo.filter_mono hFG⟩⟩

theorem bounds_ae {F : Filter A} [CountableInterFilter F] {u : A → ℝ}
    (h : Bounded F u) : ∀ᶠ y in F, F.liminf u ≤ u y ∧ u y ≤ F.limsup u :=
  (eventually_liminf_le h.2).and (eventually_le_limsup h.1)

theorem osc_nonneg {F : Filter A} [NeBot F] {u : A → ℝ} (h : Bounded F u) :
    0 ≤ osc F u := sub_nonneg.mpr (liminf_le_limsup h.1 h.2)

theorem osc_le_of_interval {F : Filter A} [NeBot F] {u : A → ℝ} {a b : ℝ}
    (h : ∀ᶠ y in F, a ≤ u y ∧ u y ≤ b) : osc F u ≤ b-a := by
  have hb : F.IsBoundedUnder (· ≤ ·) u := ⟨b, h.mono fun _ hx ↦ hx.2⟩
  have ha : F.IsBoundedUnder (· ≥ ·) u := ⟨a, h.mono fun _ hx ↦ hx.1⟩
  have hhigh := limsup_le_of_le ha.isCoboundedUnder_flip (h.mono fun _ hx ↦ hx.2)
  have hlow := le_liminf_of_le hb.isCoboundedUnder_flip (h.mono fun _ hx ↦ hx.1)
  exact sub_le_sub hhigh hlow

end BCCK.CaloricWindowBounds
