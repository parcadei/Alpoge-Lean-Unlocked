module
public import P.TwoCubic_M22568

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

theorem weierstrass_bound_of_integrable (hInt : sharp_szpiro_conjecture_1) (h_le_2504 : sharp_szpiro_inequality_of_conjecture) : sharp_szpiro_inequality :=
  h_le_2504 hInt

theorem sharp_szpiro_of_integrability (hInt : integrable_on_inv_sqrt_two_cubic) (h_le_2504 : sharp_szpiro_conjecture_of_bound) :
    two_cubic_hypothesis :=
  h_le_2504 hInt

theorem sharp_szpiro_of_polynomial_bound (abc_polynomial_bound : sharp_szpiro_conjecture_2) (h_loc_18763 : sharp_szpiro_uniform_bound_2) :
    sharp_szpiro_conjecture :=
  h_loc_18763 abc_polynomial_bound

theorem weierstrass_bound_of_finite_sum (abc_polynomial_bound : sharp_szpiro_conjecture_2) (h_loc_18763 : sharp_szpiro_uniform_bound_2)
    (h_loc_13026 : covolume_bound_of_period_lower_bound) : sharp_szpiro_condition_1 :=
  h_loc_13026 (h_loc_18763 abc_polynomial_bound)

theorem weierstrass_bound_of_dedekind (h_arg_14341 : sharp_szpiro_conjecture_1) (h_arg_5366 : sharp_szpiro_inequality_of_conjecture)
    (h_arg_9752 : integrable_on_inv_sqrt_two_cubic) (h_arg_1267 : sharp_szpiro_conjecture_of_bound) (abc_polynomial_bound : sharp_szpiro_conjecture_2)
    (h_loc_18763 : sharp_szpiro_uniform_bound_2) (hDiv : is_dedekind_bound) (h_loc_8050 : szpiro_growth_of_hypersurface_estimates)
    (h_loc_13955 : sharp_szpiro_global_condition) : period_bound_consequences :=
  fun habc ↦ h_loc_13955 (h_arg_5366 h_arg_14341) (h_arg_1267 h_arg_9752) (h_loc_18763 abc_polynomial_bound) hDiv (h_loc_8050 habc)

theorem weierstrass_bound_of_comparison (h_arg_14341 : sharp_szpiro_conjecture_1) (h_arg_5366 : sharp_szpiro_inequality_of_conjecture)
    (hComp : sharp_szpiro_conjecture_of_inequality) : sharp_szpiro_conjecture_for_two_cubics :=
  hComp (h_arg_5366 h_arg_14341)

theorem weierstrass_bound_of_local (h_loc_8485 : minimal_model_invariants_divisibility) (h_loc_10044 : szpiro_conjecture_condition)
    (h_arg_1151 : szpiro_height_bound) (h_arg_108 : szpiro_discriminant_bound_1) (h_arg_5325 : naive_curve_height_bound_via_j)
    (h_loc_12389 : sharp_szpiro_of_height_and_discriminant_bounds) : sharp_szpiro_condition :=
  h_loc_12389 (h_loc_10044 h_loc_8485) h_arg_1151 h_arg_108 h_arg_5325

theorem weierstrass_local_comparison (h_arg_14341 : sharp_szpiro_conjecture_1) (h_arg_5366 : sharp_szpiro_inequality_of_conjecture)
    (hComp : sharp_szpiro_conjecture_of_inequality) (h_loc_8485 : minimal_model_invariants_divisibility) (h_loc_10044 : szpiro_conjecture_condition)
    (h_arg_1151 : szpiro_height_bound) (h_arg_108 : szpiro_discriminant_bound_1) (h_arg_5325 : naive_curve_height_bound_via_j)
    (h_loc_12389 : sharp_szpiro_of_height_and_discriminant_bounds) (h_loc_13955 : szpiro_height_reductions_of_auxiliary_estimates) : sharp_szpiro_uniform_bound_1 :=
  (h_loc_13955 (weierstrass_bound_of_local h_loc_8485 h_loc_10044 h_arg_1151 h_arg_108 h_arg_5325 h_loc_12389)
    (weierstrass_bound_of_comparison h_arg_14341 h_arg_5366 hComp)).1

theorem weierstrass_global_comparison (h_arg_14341 : sharp_szpiro_conjecture_1) (h_arg_5366 : sharp_szpiro_inequality_of_conjecture)
    (hComp : sharp_szpiro_conjecture_of_inequality) (h_loc_8485 : minimal_model_invariants_divisibility) (h_loc_10044 : szpiro_conjecture_condition)
    (h_arg_1151 : szpiro_height_bound) (h_arg_108 : szpiro_discriminant_bound_1) (h_arg_5325 : naive_curve_height_bound_via_j)
    (h_loc_12389 : sharp_szpiro_of_height_and_discriminant_bounds) (h_loc_13955 : szpiro_height_reductions_of_auxiliary_estimates) : sharp_szpiro_height_bound :=
  (h_loc_13955 (weierstrass_bound_of_local h_loc_8485 h_loc_10044 h_arg_1151 h_arg_108 h_arg_5325 h_loc_12389)
    (weierstrass_bound_of_comparison h_arg_14341 h_arg_5366 hComp)).2

theorem weierstrass_bound_of_szpiro_2 (h_arg_14341 : sharp_szpiro_conjecture_1) (h_arg_5366 : sharp_szpiro_inequality_of_conjecture)
    (hInt : szpiro_pairing_condition) (h_loc_3049 : uniform_error_of_szpiro_bound) (h_loc_8485 : finite_place_order_hypothesis)
    (h_loc_14065 : szpiro_bound_of_conjecture_and_uniform_error) (hTop : sharp_szpiro_of_natural_inequality_bounds) : faltings_height_bound_of_natural_inequality :=
  hTop (h_arg_5366 h_arg_14341) fun ε K hε hε' hK h ↦
    h_loc_14065 ε K hε hε' hK h_loc_8485 (h_loc_3049 ε K hε hε' hK (hInt ε K h))

theorem dedekind_weierstrass_estimate_of_comparison (h_arg_14341 : sharp_szpiro_conjecture_1) (h_arg_5366 : sharp_szpiro_inequality_of_conjecture)
    (h_arg_13919 : complex_curve_area_height_bound) (h_loc_8050 : szpiro_discriminant_bound) (h_arg_758 : exists_bounded_curve_of_coprime_sum)
    (h_loc_13937 : szpiro_conductor_condition) : sharp_szpiro_discriminant_bound :=
  fun h ↦ h_loc_13937 h_arg_758 (h_loc_8050 (h_arg_5366 h_arg_14341) h_arg_13919 h)

theorem smooth_hypersurface_iff_weierstrass (residue_coordinate_projection : period_bound_consequences) (h_arg_10951 : sharp_szpiro_discriminant_bound) :
    SmoothHypersurfaceEstimates ↔ two_cubic_sharp_szpiro_conjecture :=
  ⟨fun h ↦ (residue_coordinate_projection h).1, h_arg_10951⟩

theorem sharp_szpiro_reduction (h_loc_6384 : sharp_szpiro_conjecture_3) (h_loc_13026 : sharp_szpiro_conjecture_implication) :
    weierstrass_integral_eq_period_covolume :=
  h_loc_13026 h_loc_6384

theorem number_field_weierstrass_comparison (h_arg_14341 : sharp_szpiro_conjecture_1) (h_arg_5366 : sharp_szpiro_inequality_of_conjecture)
    (h_arg_13919 : complex_curve_area_height_bound) (hComp : sharp_szpiro_local_condition) : sharp_szpiro_conductor_bound :=
  hComp (h_arg_5366 h_arg_14341) h_arg_13919

end Corollaries_1
