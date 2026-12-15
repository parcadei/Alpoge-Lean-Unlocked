module
public import P.SequenceBoundAddLeIterate_M49338
public import P.LeIterateSequenceBound_M68580
public import P.ExistsPrimitivePolynomialPresentation_M26896
public import P.ComputableIteratedJump_M20363

@[expose] public section

namespace Corollaries_1.GeneratedCotangent_1

theorem arithmetic_bound_of_specialization {G G' : ℕ → ℕ} (blo_104 : w_arith.V.EffectiveForm_1.theta_locus_at 4 G G')
    (hL : w_arith.V.EffectiveForm_1.StableLiftFamily G w_arith.V.EffectiveForm_1.Pol_100.EquivariantRadialContraction) (h_loc_23519 : w_arith.V.EffectiveForm_1.Field.independent_specialization)
    (h_lt_1275 : w_arith.V.EffectiveForm_1.Field.coordinate_condition_of_specialization) (h_loc_17789 : w_arith.V.EffectiveForm_1.Field.uniform_polynomial_condition)
    (h_loc_19122 : w_arith.V.EffectiveForm_1.StableLiftFamily G w_arith.V.EffectiveForm_1.Field.log_height_bound_of_nonvanishing)
    (h_loc_13832 : w_arith.V.EffectiveForm_1.StableLiftFamily G w_arith.V.EffectiveForm_1.Field.absolute_height_condition_37)
    (hF : w_arith.V.EffectiveForm_1.uniform_arithmetic_bounds_1 G (w_arith.V.EffectiveForm_1.faltings_coset_bound G)) :
    effective_faltings_coset_bounds G' (w_arith.V.EffectiveForm_1.faltings_coset_bound G') :=
  field_extension_principle_4 G G' blo_104 hL h_loc_23519 h_lt_1275 h_loc_17789 h_loc_19122 h_loc_13832 hF

theorem height_bound_of_uniform_arithmetic_bounds {G G' : ℕ → ℕ} (blo_104 : w_arith.V.EffectiveForm_1.theta_locus_at 4 G G')
    (hL : w_arith.V.EffectiveForm_1.StableLiftFamily G w_arith.V.EffectiveForm_1.Pol_100.EquivariantRadialContraction) (h_lt_1275 : w_arith.V.EffectiveForm_1.Field.coordinate_condition_of_specialization)
    (hF : w_arith.V.EffectiveForm_1.uniform_arithmetic_bounds_1 G (w_arith.V.EffectiveForm_1.faltings_coset_bound G)) :
    effective_faltings_coset_bound_1 (w_arith.V.EffectiveForm_1.faltings_coset_bound G') :=
  log_cotangent_criterion G G' blo_104 hL h_lt_1275 hF

theorem height_bound_of_specialization {G G' : ℕ → ℕ} (blo_104 : w_arith.V.EffectiveForm_1.theta_locus_at 4 G G')
    (hL : w_arith.V.EffectiveForm_1.StableLiftFamily G w_arith.V.EffectiveForm_1.Pol_100.EquivariantRadialContraction) (h_loc_23519 : w_arith.V.EffectiveForm_1.Field.independent_specialization)
    (h_lt_1275 : w_arith.V.EffectiveForm_1.Field.coordinate_condition_of_specialization) (h_loc_17789 : w_arith.V.EffectiveForm_1.Field.uniform_polynomial_condition)
    (h_loc_19122 : w_arith.V.EffectiveForm_1.StableLiftFamily G w_arith.V.EffectiveForm_1.Field.log_height_bound_of_nonvanishing)
    (h_loc_13832 : w_arith.V.EffectiveForm_1.StableLiftFamily G w_arith.V.EffectiveForm_1.Field.absolute_height_condition_37)
    (hF : w_arith.V.EffectiveForm_1.uniform_arithmetic_bounds_1 G (w_arith.V.EffectiveForm_1.faltings_coset_bound G)) : log_height_le_weight_discr_of_aeval_ne_zero :=
  dedekind_condition_of_polynomial_bounds _ _ (arithmetic_bound_of_specialization blo_104 hL h_loc_23519 h_lt_1275 h_loc_17789 h_loc_19122 h_loc_13832 hF)

theorem height_bound_of_uniform_estimates {G G' : ℕ → ℕ} (blo_104 : w_arith.V.EffectiveForm_1.theta_locus_at 4 G G')
    (hL : w_arith.V.EffectiveForm_1.StableLiftFamily G w_arith.V.EffectiveForm_1.Pol_100.EquivariantRadialContraction) (h_lt_1275 : w_arith.V.EffectiveForm_1.Field.coordinate_condition_of_specialization)
    (hF : w_arith.V.EffectiveForm_1.uniform_arithmetic_bounds_1 G (w_arith.V.EffectiveForm_1.faltings_coset_bound G)) : log_height_discr_bound_of_closed_family :=
  polynomial_criterion_of_coefficient_bound _ (height_bound_of_uniform_arithmetic_bounds blo_104 hL h_lt_1275 hF)

end Corollaries_1.GeneratedCotangent_1
