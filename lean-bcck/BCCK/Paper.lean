module

public import BCCK.Paper.Foundations
public import BCCK.Paper.MildSolutions
public import BCCK.Paper.Regularity
public import BCCK.Paper.Flow
public import BCCK.Paper.Intermittency
public import BCCK.Paper.Gasket
public import BCCK.Paper.Statements

/-! # Principal statements of the revised BCCK paper

This is the paper-facing entry point. The named checks below select the actual
proved declarations in the imported modules, without replacing their types by
new abstractions. Run `lake env lean BCCK/Paper.lean` to print the elaborated
statements and their axiom dependencies. See `docs/paper-review.md` for the
source-hypothesis correspondence and its limitations.
-/

/-! ## A-existence -/
#check @BCCK.ColoredBoundedUniqueness.exists_unique_bounded
#print axioms BCCK.ColoredBoundedUniqueness.exists_unique_bounded
#check @BCCK.AmendedTheoremA.White.exists_unique_amended
#print axioms BCCK.AmendedTheoremA.White.exists_unique_amended

/-! ## A-chaos -/
#check @BCCK.AmendedTheoremA.Colored.ae_eq_chaos
#print axioms BCCK.AmendedTheoremA.Colored.ae_eq_chaos
#check @BCCK.AmendedTheoremA.White.ae_eq_chaos
#print axioms BCCK.AmendedTheoremA.White.ae_eq_chaos
#check @BCCK.ColoredSourceChaosSum.hasSum_value
#print axioms BCCK.ColoredSourceChaosSum.hasSum_value
#check @BCCK.WhiteSourceChaosSum.hasSum_value
#print axioms BCCK.WhiteSourceChaosSum.hasSum_value

/-! ## A-moments -/
#check @BCCK.AmendedTheoremAMoments.colored_finite_time_moments
#print axioms BCCK.AmendedTheoremAMoments.colored_finite_time_moments
#check @BCCK.WhiteChaosMomentRate.finite_time_moments
#print axioms BCCK.WhiteChaosMomentRate.finite_time_moments

/-! ## A-positivity -/
#check @BCCK.AmendedTheoremA.Colored.ae_nonneg
#print axioms BCCK.AmendedTheoremA.Colored.ae_nonneg
#check @BCCK.AmendedTheoremA.White.ae_nonneg
#print axioms BCCK.AmendedTheoremA.White.ae_nonneg
#check @BCCK.AmendedTheoremA.Colored.ae_pos
#print axioms BCCK.AmendedTheoremA.Colored.ae_pos
#check @BCCK.AmendedTheoremA.White.ae_pos
#print axioms BCCK.AmendedTheoremA.White.ae_pos

/-! ## mild-integrability -/
#check @BCCK.RevisedMildMomentClass.Colored.term
#print axioms BCCK.RevisedMildMomentClass.Colored.term
#check @BCCK.RevisedMildMomentClass.Colored.terminal_sq_bound
#print axioms BCCK.RevisedMildMomentClass.Colored.terminal_sq_bound
#check @BCCK.RevisedMildMomentClass.White.term
#print axioms BCCK.RevisedMildMomentClass.White.term
#check @BCCK.RevisedMildMomentClass.White.terminal_sq_bound
#print axioms BCCK.RevisedMildMomentClass.White.terminal_sq_bound

/-! ## B -/
#check @BCCK.AmendedTheoremB.Colored.holder_modification
#print axioms BCCK.AmendedTheoremB.Colored.holder_modification
#check @BCCK.AmendedTheoremB.White.holder_modification
#print axioms BCCK.AmendedTheoremB.White.holder_modification

/-! ## B-increments -/
#check @BCCK.StandingAssumption.increment_moments_colored
#print axioms BCCK.StandingAssumption.increment_moments_colored
#check @BCCK.StandingAssumption.increment_moments_white
#print axioms BCCK.StandingAssumption.increment_moments_white

/-! ## structural-wBE -/
#check @BCCK.SourceStandingHeatHarnackApplication.source
#print axioms BCCK.SourceStandingHeatHarnackApplication.source

/-! ## C -/
#check @BCCK.AmendedTheoremC.exists_rate
#print axioms BCCK.AmendedTheoremC.exists_rate
#check @BCCK.SourceWhiteLyapunovRate.exists_rate
#print axioms BCCK.SourceWhiteLyapunovRate.exists_rate

/-! ## D -/
#check @BCCK.AmendedTheoremD.main
#print axioms BCCK.AmendedTheoremD.main
#check @BCCK.AmendedTheoremDWhite.main
#print axioms BCCK.AmendedTheoremDWhite.main

/-! ## D-constants -/
#check @BCCK.StandingAssumption.theoremC_colored
#print axioms BCCK.StandingAssumption.theoremC_colored
#check @BCCK.StandingAssumption.theoremC_white
#print axioms BCCK.StandingAssumption.theoremC_white
#check @BCCK.StandingAssumption.theoremD_colored
#print axioms BCCK.StandingAssumption.theoremD_colored
#check @BCCK.StandingAssumption.theoremD_white
#print axioms BCCK.StandingAssumption.theoremD_white

/-! ## kernel -/
#check @BCCK.WhiteNonnegativeKernel.kernel
#print axioms BCCK.WhiteNonnegativeKernel.kernel
#check @BCCK.ColoredNonnegativeKernel.kernel
#print axioms BCCK.ColoredNonnegativeKernel.kernel
#check @BCCK.WhiteNonnegativeKernel.measurable_kernel
#print axioms BCCK.WhiteNonnegativeKernel.measurable_kernel
#check @BCCK.ColoredNonnegativeKernel.measurable_kernel
#print axioms BCCK.ColoredNonnegativeKernel.measurable_kernel
#check @BCCK.WhiteRawIntervalVersion.exists_kernel
#print axioms BCCK.WhiteRawIntervalVersion.exists_kernel
#check @BCCK.ColoredRawIntervalVersion.exists_kernel
#print axioms BCCK.ColoredRawIntervalVersion.exists_kernel
#check @BCCK.WhiteKernelRepresentation.representation
#print axioms BCCK.WhiteKernelRepresentation.representation
#check @BCCK.ColoredKernelRepresentation.representation
#print axioms BCCK.ColoredKernelRepresentation.representation
#check @BCCK.NonnegativeKernelOperator.apply
#print axioms BCCK.NonnegativeKernelOperator.apply
#check @BCCK.WhiteJointKernelFlow.mean_profile
#print axioms BCCK.WhiteJointKernelFlow.mean_profile
#check @BCCK.ColoredJointKernelFlow.mean_profile
#print axioms BCCK.ColoredJointKernelFlow.mean_profile

/-! ## kernel-laws -/
#check @BCCK.WhitePositiveKernelLaws.independent
#print axioms BCCK.WhitePositiveKernelLaws.independent
#check @BCCK.ColoredPositiveKernelLaws.independent
#print axioms BCCK.ColoredPositiveKernelLaws.independent
#check @BCCK.WhitePositiveKernelLaws.stationary
#print axioms BCCK.WhitePositiveKernelLaws.stationary
#check @BCCK.ColoredPositiveKernelLaws.stationary
#print axioms BCCK.ColoredPositiveKernelLaws.stationary
#check @BCCK.WhiteKernelOperatorStationary.stationary
#print axioms BCCK.WhiteKernelOperatorStationary.stationary
#check @BCCK.ColoredKernelOperatorStationary.stationary
#print axioms BCCK.ColoredKernelOperatorStationary.stationary
#check @BCCK.WhiteJointKernelFlow.composition
#print axioms BCCK.WhiteJointKernelFlow.composition
#check @BCCK.ColoredJointKernelFlow.composition
#print axioms BCCK.ColoredJointKernelFlow.composition
#check @BCCK.WhitePositiveKernelLaws.reversal
#print axioms BCCK.WhitePositiveKernelLaws.reversal
#check @BCCK.ColoredPositiveKernelLaws.reversal
#print axioms BCCK.ColoredPositiveKernelLaws.reversal

/-! ## kernel-moments -/
#check @BCCK.WhiteKernelMoment.kernel_moment
#print axioms BCCK.WhiteKernelMoment.kernel_moment
#check @BCCK.ColoredKernelMoment.kernel_moment
#print axioms BCCK.ColoredKernelMoment.kernel_moment
#check @BCCK.WhiteKernelMoment.profile_moment
#print axioms BCCK.WhiteKernelMoment.profile_moment
#check @BCCK.ColoredKernelMoment.profile_moment
#print axioms BCCK.ColoredKernelMoment.profile_moment

/-! ## gasket-existence -/
#check @BCCK.GasketAmendedTheoremA.white_exists_unique
#print axioms BCCK.GasketAmendedTheoremA.white_exists_unique
#check @BCCK.GasketAmendedTheoremA.colored_exists_unique
#print axioms BCCK.GasketAmendedTheoremA.colored_exists_unique

/-! ## gasket-scaling -/
#check @BCCK.GasketCanonicalSolutionDilation.white_field
#print axioms BCCK.GasketCanonicalSolutionDilation.white_field
#check @BCCK.GasketCanonicalSolutionDilation.colored_field
#print axioms BCCK.GasketCanonicalSolutionDilation.colored_field
#check @BCCK.GasketCanonicalRateDilation.white_rate
#print axioms BCCK.GasketCanonicalRateDilation.white_rate
#check @BCCK.GasketCanonicalRateDilation.colored_rate
#print axioms BCCK.GasketCanonicalRateDilation.colored_rate
