module
public import P.IntegralCoefficientBounds_M95185

@[expose] public section

namespace Corollaries_1.intermediate_field_valuation_extension_condition

open Polynomial

theorem integer_polynomial_condition : dedekind_ideal_condition_42 := by
  intro g hpos hsep hdisc
  set G := g.map (Int.castRingHom ℚ) with hG
  have exists_weighted_homogeneous_monic_relation : G.natDegree = g.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) g
  have hres : resultant G (derivative G) = 0 := by
    have h_loc_11894 : resultant G (derivative G) =
        resultant G (derivative G) g.natDegree (g.natDegree - 1) := by
      rw [natDegree_derivative, exists_weighted_homogeneous_monic_relation]
    rw [h_loc_11894, hG, derivative_map, resultant_map_map,
      resultant_deriv (natDegree_pos_iff_degree_pos.mp hpos), hdisc, mul_zero, map_zero]
  exact (resultant_eq_zero_iff.mp hres).2 hsep

end Corollaries_1.intermediate_field_valuation_extension_condition
