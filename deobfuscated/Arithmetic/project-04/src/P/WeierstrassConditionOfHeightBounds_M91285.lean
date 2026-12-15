module
public import P.CurveOfInvariants_M50496

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.WeierstrassPlaces

theorem weierstrass_condition_of_height_bounds (h₁ : log_norm_le_degree_height) (h₂ : log_height_polynomial_eval_le)
    (h₃ : tuple_height_bound) (h₄ : torsion_abscissa_bound) (h₅ : weierstrass_arithmetic_condition_4)
    (h₆ : period_point_is_torsion) (h₇ : torsion_finite_place_bounds) (h₈ : weierstrass_arithmetic_reduction)
    (h₉ : weierstrass_number_field_condition_11) (h₁₀ : weierstrass_height_condition_14) : elliptic_degree_bound := by
  intro h_subset_71 hSP h_loc_16540 h_loc_20356 h_loc_15757
  have hW := h₅ h_subset_71
  exact h₁₀ h₁ h₂ h₃ (h₇ (h₆ hW) (h₄ h_loc_20356) h_loc_15757) (h₉ hSP h_loc_16540 h_loc_15757 hW (h₈ h_subset_71))

end Corollaries_1.zilber_pink_conjecture_1.WeierstrassPlaces
