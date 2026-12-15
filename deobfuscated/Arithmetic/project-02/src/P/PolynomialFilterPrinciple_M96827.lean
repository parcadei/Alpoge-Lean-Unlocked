import P.RootNormLeCoefficientSum_M99463
import P.ExistsCoordinateRepresentative_M57397

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

theorem polynomial_filter_principle : jacobian_polynomial_family_condition := by
  intro hL hF B γ k d φ f u hB hk hφ hf he hN
  obtain ⟨b, x, H⟩ := exists_local_branches hF hB hk hφ hf he
  obtain ⟨Δ, hΔ, hloc⟩ := exists_nonzero_discriminant H.cofinite
  obtain ⟨hS, exists_weighted_homogeneous_monic_relation⟩ := hloc.degree_integer_array hΔ hk H.natDegree
  refine ⟨Δ, x, hS, exists_weighted_homogeneous_monic_relation, H.point, fun y hy => H.integral_frame_root_estimate hy, fun h => ⟨?_, H.exists_coordinate_representative hL.germ_control_of_bounded_norm hS hloc hN⟩⟩
  rintro ⟨y, hy⟩
  obtain ⟨orbit_height, noe_100⟩ := H.plane_parametrization_of_vanishing Δ y
  refine ⟨(hL.germ_control_of_bounded_norm 1 _ _ hS).2.2.1 _ _ orbit_height fun z hz => (hy z hz).symm, fun β => ?_⟩
  obtain ⟨r, hr, M, hM⟩ := noe_100 β
  exact ⟨r, hr, M, fun z hz => (hy z ⟨mem_univ _, hz.2⟩).symm ▸ hM z hz⟩

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
