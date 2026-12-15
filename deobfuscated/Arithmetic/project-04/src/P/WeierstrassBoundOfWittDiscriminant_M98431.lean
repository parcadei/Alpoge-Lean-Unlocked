module
public import P.NumberFieldBoundParameters_M94702
public import P.ModularExpansionCondition_M70882
public import P.ComplexCurveRelation_M91373

@[expose] public section

namespace Corollaries_1

theorem weierstrass_bound_of_witt_discriminant (h_arg_4389 : witt_discriminant_condition) (h_le_8207 : modular_lifting_condition_1)
    (h_loc_14264 : weierstrass_local_and_reduction_of_prime) (h_loc_5159 : exceptional_prime_j_estimate_reduction) (h_le_7042 : elliptic_period_condition)
    (hTop : modular_curve_reduction_condition) : mod_prime_surjectivity_of_large_prime_1 :=
  have hL : dedekind_prime_ideal_condition_2 := fun p _ t hp ht => by
    obtain ⟨N₀, m₀, c, F, h⟩ := h_arg_4389 p t hp ht
    exact h_le_8207 p t N₀ m₀ c F hp ht h
  hTop h_le_7042 (h_loc_5159 hL) (h_loc_14264 hL).1

def uniform_weierstrass_height_of_local_conditions : Prop :=
  mod_prime_surjectivity_of_large_prime_1 → weierstrass_prime_fourth_root_bound → weierstrass_integrality_condition_1 → joint_j_height_log_prime_bound →
    curve_relation_of_nonequivalence → weierstrass_relation_implication → uniform_weierstrass_height_condition

end Corollaries_1
