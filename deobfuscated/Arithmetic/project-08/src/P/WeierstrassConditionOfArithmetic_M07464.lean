module
public import P.PointsGaloisRelated_M48646

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.LinearRelations

theorem weierstrass_condition_of_arithmetic (h_arg_14285 : weierstrass_period_condition_6) (h_loc_8485 : period_pair_scaling_laws)
    (h_loc_6057 : weierstrass_number_field_hypothesis) (hAdd : galois_related_points_add) (h_arg_3922 : torsion_coordinates_algebraic_1)
    (h_arg_7140 : galois_action_on_torsion_coordinates) (h_loc_5159 : weierstrass_period_bound) (h_arg_2286 : bounded_extension_containing_delta_and_roots)
    (h_arg_13276 : weierstrass_torsion_condition) : elliptic_field_condition_of_szpiro_and_serre := by
  intro hU h_subset_71 h_loc_17789 hSA
  exact h_arg_13276 hU h_loc_8485 h_loc_6057 (h_loc_5159 hSA) h_arg_2286
    (h_arg_7140 (h_arg_14285 h_subset_71) (h_arg_3922 hU h_subset_71 h_loc_17789) hAdd)

end Corollaries_1.zilber_pink_conjecture_1.LinearRelations
