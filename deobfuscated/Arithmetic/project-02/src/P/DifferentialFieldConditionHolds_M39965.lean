import P.ExistsLaurentBasisDualTangent_M67535
import P.ExistsMonicBivariateRelation_M77710
import P.EventuallySeparableOfIrreducible_M04800
import P.ConeConditionOfPrimeWindows_M00047

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

theorem differential_field_condition_holds_1 : differential_field_condition := by
  intro A γ k φ f hA hk hφ hf
  obtain ⟨n, b, -, hb⟩ := exists_laurent_basis_dual_tangent hA hk hφ hf
  obtain ⟨c, hc⟩ := hb.exists_monic_bivariate_relation hk hφ hf
  exact ⟨⟨b, hb⟩, ⟨c, hc, fun c' hc' => eq_of_laurent_vanishing hφ hf hc' hc⟩, hb.affine_open_field_points, fun d u hu =>
    ⟨eventually_separable_fiber hk hφ hf hu, fun T => ⟨plane_polynomial_monic_and_degree hk u T, nat_degree_plane_polynomial_1 hk u T, hb.fiber_eval_surj_on hk hφ hf hu⟩⟩⟩

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
