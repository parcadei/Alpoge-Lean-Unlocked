import P.HomogeneousEliminationData_M21129
import P.NormTorusMapApply_M10841

set_option autoImplicit false
noncomputable section
open Filter Topology
namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem analytic_norm_estimate_2 : analytic_differential_condition := by
  intro n F _ _ _ f y h
  let e := (Module.finBasis ℂ F).equivFunL
  obtain ⟨D, hD, o, m⟩ := eventually_nhds_iff.1 h
  have a : AnalyticAt ℂ (fun x j => e (f x) j) y := AnalyticAt.pi fun j => LocalUnitEstimates.continuous_on_ball_of_separating_family (fun x => e (f x) j) D o
    (fun x k => (differentiableAt_pi.1 (e.differentiableAt.comp x (hD x k)) j).differentiableWithinAt) y m
  exact ((e.symm.toContinuousLinearMap.analyticAt _).comp a).congr (.of_forall fun x => e.symm_apply_apply (f x))

end ProjectiveVarieties_1.centralizes_rational_vector
