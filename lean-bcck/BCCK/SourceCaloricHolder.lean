module
public import BCCK.CaloricContinuousVersion
public import BCCK.OriginalWeakCaloricFamily
public import BCCK.AhlforsProper

/-! # The source PHI-to-Hölder assertion on the original form and metric -/

@[expose] public section
open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace BCCK.SourceCaloricHolder
open CaloricWindowBounds ParabolicHarnackCylinders CaloricInteriorGeometry CaloricInteriorCover
open SourceDirichletFormContract

variable {X V : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (μ : Measure X) (o : X) (dh dw c C : ℝ) (hc : 0 < c) (hdw : 2 ≤ dw)
  (hlo : ∀ x : X, ∀ R > 0, ENNReal.ofReal (c*R^dh) ≤ μ (Metric.ball x R))
  (hhi : ∀ x : X, ∀ R > 0, μ (Metric.ball x R) ≤ ENNReal.ofReal (C*R^dh))
  (j : V →L[ℝ] Lp ℝ 2 μ) (hDir : Dirichlet μ j) (hReg : Regular μ j)
  (hLoc : StronglyLocal μ j)

include o hc hdw hlo hhi hDir hReg hLoc in
/-- Parabolic Harnack implies the actual interior Hölder estimate for
bounded weak caloric functions on the original strongly local form. -/
theorem source_version :
    let : ProperSpace X := AhlforsProper.properSpace μ dh c C hc hlo hhi
    let : SecondCountableTopology X := AhlforsSeparability.secondCountable_of_ahlfors o dh c C hc hlo hhi
    let : Measure.IsOpenPosMeasure μ := HeatKernelPointwise.openPos_of_lower μ dh c hc hlo
    let cal := OriginalWeakCaloricFamily.family μ j hReg hDir.markov hLoc
    (∃ H : Parameters, WeakHarnack μ cal H dw) →
    ∃ η K : ℝ, 0 < η ∧ η < 1 ∧ 0 < K ∧
      ∀ (D : Cylinder X), 0 < D.radius → ∀ u : ℝ × X → ℝ,
      OriginalWeakCaloricFamily.IsCaloric μ j (Ioo (D.time-D.radius^dw) D.time)
        (Metric.ball D.center D.radius) u →
      Bounded (windowOf μ dw D) u →
      let I := region dw ⟨D.time,D.center,D.radius/4⟩
      ∃ v : I → ℝ, Continuous v ∧
        (∀ t ∈ Ioo (D.time-(D.radius/4)^dw) D.time,
          ∀ᵐ x ∂μ.restrict (Metric.ball D.center (D.radius/4)),
            ∃ hx : (t,x) ∈ I, v ⟨(t,x),hx⟩ = u (t,x)) ∧
        ∀ z w : I, |v z-v w| ≤
          K * osc (windowOf μ dw D) u * (separation dw z.val w.val/D.radius)^η := by
  let : ProperSpace X := AhlforsProper.properSpace μ dh c C hc hlo hhi
  let : SecondCountableTopology X := AhlforsSeparability.secondCountable_of_ahlfors o dh c C hc hlo hhi
  let : Measure.IsOpenPosMeasure μ := HeatKernelPointwise.openPos_of_lower μ dh c hc hlo
  dsimp only
  rintro ⟨H,hH⟩
  exact CaloricContinuousVersion.version μ dw (one_le_two.trans hdw) H
    (OriginalWeakCaloricFamily.family μ j hReg hDir.markov hLoc) hH

end BCCK.SourceCaloricHolder
