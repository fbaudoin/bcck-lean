module
public import BCCK.GasketProperness

/-! # Local compactness in the original intrinsic topology -/

@[expose] public section
namespace BCCK.GasketIntrinsicLocalCompactness
open GasketDilationSpace

theorem locallyCompact :
    @LocallyCompactSpace Space GasketIntrinsicMetric.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
  @locallyCompact_of_proper Space GasketIntrinsicMetric.metric.toPseudoMetricSpace
    GasketProperness.intrinsic_proper

end BCCK.GasketIntrinsicLocalCompactness
